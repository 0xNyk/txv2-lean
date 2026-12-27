#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "src/ballet/txn/fd_txn.h"

static int hexval(int c){ if(c>='0'&&c<='9') return c-'0'; if(c>='a'&&c<='f') return c-'a'+10; if(c>='A'&&c<='F') return c-'A'+10; return -1; }

int main(int argc, char ** argv) {
  FILE * f = fopen(argv[1], "r");
  if(!f) { perror("open"); return 2; }
  char * line = NULL; size_t cap = 0; ssize_t n;
  static uchar out[65536];
  while((n = getline(&line, &cap, f)) > 0) {
    char * tab = strchr(line, '\t');
    if(!tab) continue;
    *tab = 0;
    char * hex = tab+1;
    ulong len = strcspn(hex, "\r\n")/2;
    uchar * buf = malloc(len ? len : 1);
    for(ulong i=0;i<len;i++) buf[i] = (uchar)(hexval(hex[2*i])*16 + hexval(hex[2*i+1]));
    memset(out, 0, sizeof(out));
    ulong rc = fd_txn_parse(buf, len, out, NULL);
    if(rc) {
      fd_txn_t const * t = (fd_txn_t const *)out;
      printf("%s\t%lu\tok\tversion=%u\tsigs=%u\tmsg_off=%u\tsig_off=%u\tmsg_sz=%lu\n", line, len,
        (unsigned)t->transaction_version, (unsigned)t->signature_cnt, (unsigned)t->message_off, (unsigned)t->signature_off,
        (ulong)fd_txn_msg_sz(t, len));
    } else {
      printf("%s\t%lu\treject\n", line, len);
    }
    free(buf);
  }
  fclose(f);
  return 0;
}
