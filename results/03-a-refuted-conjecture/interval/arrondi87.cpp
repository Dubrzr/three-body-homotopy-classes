// modes d'arrondi du x87 (mantisse de 64 bits), dans une unite de compilation separee pour que le compilateur ne deplace pas les calculs
#include "arrondi87.h"
static const unsigned short PRES=0x037f,BAS=0x077f,HAUT=0x0b7f,ZERO=0x0f7f;
void Arrondi87::roundNearest(){asm volatile("fldcw %0"::"m"(PRES):"memory");}
void Arrondi87::roundUp(){asm volatile("fldcw %0"::"m"(HAUT):"memory");}
void Arrondi87::roundDown(){asm volatile("fldcw %0"::"m"(BAS):"memory");}
void Arrondi87::roundCut(){asm volatile("fldcw %0"::"m"(ZERO):"memory");}
