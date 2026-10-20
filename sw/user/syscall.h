/* Appels système : voir sys.s. */
#ifndef SYSCALL_H
#define SYSCALL_H
#define NO_MSG 0xFFFFFFFFu
extern void sys_send(unsigned e, unsigned v);
extern unsigned sys_recv(unsigned e);  /* NO_MSG si rien */
extern void sys_yield(void);
#endif
