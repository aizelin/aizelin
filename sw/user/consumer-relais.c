/* Consommateur de la variante relais (N = 3) : reçoit sur l'endpoint 1 (venant du relais) et écrit sur le port de sortie. */
#include "syscall.h"
#include "platform.h"

int main(void)
{
  for (;;) {
    unsigned c = sys_recv(1);
    if (c != NO_MSG) *OUT_PORT = c << 16;
    sys_yield();
  }
  return 0;
}
