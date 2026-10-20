/* Consommateur : reçoit sur l'endpoint 0 et écrit sur l'UART. */
#include "syscall.h"
#include "platform.h"

int main(void)
{
  for (;;) {
    unsigned c = sys_recv(0);
    if (c != NO_MSG) *UART_TX = (unsigned char) c;
    sys_yield();
  }
  return 0;
}
