"""Check the block costs, finite differences, unique split and table entries."""
from math import comb


def initial(e, n):
    return e**3+e**2+2*e+1+2*(n-1)*(e+1)


def cost(h, c, n):
    e = 2*c
    pairs = 3*e**2+7*e+2*n+4
    triples = 24*(e+2)
    return initial(e, n)+h*pairs+comb(h, 2)*triples+comb(h, 3)*48


def formula(h, c):
    m = c+h
    return 8*m**3+4*m**2+4*m+1-2*h*(6*c*c+7*c+h+2)


def check(last=256):
    examples = {15: (27961, 21191), 18: (48025, 36553),
                21: (75937, 57975), 22: (87209, 66665)}
    for m in range(last+1):
        values = []
        for h in range(m+1):
            c = m-h
            v = formula(h, c)
            if v != cost(h, c, h+1):
                raise ValueError((h, c, v))
            if formula(h+1, c)-formula(h, c+1) != 2*h*(12*c+11)-2*(6*c*c+7*c+3):
                raise ValueError((h, c))
            values.append(v)
        opt = min(values)
        if values.count(opt) != 1 or values.index(opt) != (m+2)//3:
            raise ValueError((m, opt))
        if m in examples and (values[0], opt) != examples[m]:
            raise ValueError((m, values[0], opt))
    print(f"Checked {comb(last+2, 2)} splits including the four examples.")


if __name__ == "__main__":
    check()
