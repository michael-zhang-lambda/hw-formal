import random,gen_in
def half(r):
    x=r.random()
    if x<0.6:
        hi=r.choice([0xB8,0xBA,0xBC,0xBE,0xBA,0xBA])
        return (hi<<8)|(r.randrange(4,16)<<4)|(r.randrange(4)<<2)|2
    if x<0.7: return 0xAC00|(r.getrandbits(3)<<7)|(r.choice([1,3])<<5)|(r.getrandbits(3)<<2)|2
    if x<0.85: return r.getrandbits(16)
    return r.getrandbits(14)<<2|1
class G(gen_in.Gen):
    def __init__(s,r):
        super().__init__(r); s.word=0
        for k in range(32):
            s.bias[str(16724+2*k)]=(lambda k: lambda rr,p: (s.word>>k)&1 if rr.random()<0.95 else None)(k)
    def next_inputs(s,S,tries=200):
        s.word=(half(s.r)<<16)|half(s.r)
        return super().next_inputs(S,tries)
