/* Consommateur : reçoit sur l'endpoint 0 et écrit sur le port de sortie. */
#include "syscall.h"
#include "platform.h"

int main(void)
{
  for (;;) {
    unsigned c = sys_recv(0);
    if (c != NO_MSG) *OUT_PORT = c << 16;
    sys_yield();
  }
  return 0;
}
