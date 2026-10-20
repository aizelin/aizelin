/* Producteur : envoie les caractères du message sur l'endpoint 0, un par tour. */
#include "syscall.h"

static const char msg[] = "Hello from CompCert\n";

int main(void)
{
  unsigned i = 0;
  for (;;) {
    sys_send(0, (unsigned) msg[i]);
    i = (msg[i + 1] == 0) ? 0 : i + 1;
    sys_yield();
  }
  return 0;
}
