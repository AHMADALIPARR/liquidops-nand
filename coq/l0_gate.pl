#!/usr/bin/env perl
# SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
# l0_gate.pl — Zero-dependency L0 structural & vacuity gate for Lean 4 / Coq
use strict;
use warnings;

my $file = $ARGV[0] or die "Usage: $0 <source.lean|source.v>\n";
open(my $fh, '<', $file) or die "REJECT: cannot open $file: $!\n";

my $in_block_comment = 0;
my $line_num = 0;
my @violations;

while (my $line = <$fh>) {
    $line_num++;
    # Strip Lean/Coq single-line comments and track block comments
    my $clean = $line;
    if ($file =~ /\.lean$/) {
        # Block comments (/-- ... -/ and /- ... -/) FIRST: the doc opener
        # /-- contains --, so stripping -- line comments first eats the
        # opener and leaves the block body looking like code (false
        # positive on doc comments mentioning a forbidden token).
        if ($in_block_comment) {
            if ($clean =~ s/^.*?-\///) {
                $in_block_comment = 0;
            } else {
                next;
            }
        }
        while ($clean =~ s{/-.*?-/}{}) { }
        if ($clean =~ m{/-}) {
            $clean =~ s{/-.*$}{};
            $in_block_comment = 1;
        }
        # Line comments: -- starts one unless it is the /-- opener,
        # already handled above as a block opener.
        $clean =~ s/(?<!\/)--.*$//;
    } elsif ($file =~ /\.v$/) {
        while ($clean =~ s/\(\*.*?(?:\*\)|$)//) {
            $in_block_comment = 1 if $& !~ /\*\)$/;
        }
        if ($in_block_comment) {
            if ($line =~ s/^.*?\*\)//) {
                $in_block_comment = 0;
                $clean = $line;
            } else {
                next;
            }
        }
    }

    # Hard rejection tokens outside comments
    if ($clean =~ /\b(sorry|sorryAx|Admitted|Lean\.ofReduceBool|native_decide)\b/) {
        push @violations, "Line $line_num: forbidden proof hole/reduction token '$1'";
    }
    if ($clean =~ /^\s*(axiom|Axiom|Parameter|Conjecture)\b/) {
        push @violations, "Line $line_num: global axiom/parameter declaration forbidden by Constraint 4";
    }
}
close($fh);

# Run compiler linter check if Lean 4 file
if ($file =~ /\.lean$/) {
    my $out = `lean -Dlinter.unusedVariables=true "$file" 2>&1`;
    my $rc  = $? >> 8;
    push @violations, "lean exit $rc:\n$out" if $rc != 0;
    while ($out =~ /unused variable [`']([^'`]+)[`']/g) {
        my $var = $1;
        if ($var =~ /^(inst|instance|map|budget|lattice|round|state|Q)$/i) {
            push @violations, "VACUITY SIGNATURE: unused protected parameter '$var'";
        }
    }
}

if (@violations) {
    print STDERR "REJECT $file:\n  - " . join("\n  - ", @violations) . "\n";
    exit 1;
}

print "ADMIT $file, exit 0\n";
exit 0;
