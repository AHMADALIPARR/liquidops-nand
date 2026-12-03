global _start
section .text
_start:
    mov edi, 42
    mov eax, 60
    syscall
