from fractions import Fraction as F

# minimum, E, D, T, R, pi, secondary peak (probabilities in millionths except pi)
ROWS = {
    19: (4222, '9.401', '11.271', '18.20', '15.33', '.261', '44.151'),
    18: (2328, '19.024', '23.176', '37.9', '32.6', '.257', '87.194'),
    17: (1278, '38.649', '48.042', '79.4', '68.3', '.259', '169.388'),
    16: (714, '78.285', '97.122', '161.1', '145.3', '.287', '321.532'),
}
# (normalization, cut in thousandths, sum of excesses in thousandths)
EXCESS = {16:(714,177,132),17:(1278,168,108),18:(2328,150,150),19:(4000,130,180)}
# Unweighted and weighted cubic proxies, maximum numerator for the weight over 512
MOM = {16:('160.78','144.68',2560),17:('79.21','67.90',2250),
       18:('37.73','32.28',1970),19:('18.11','15.18',1870)}

def config(k):
    row=ROWS[k]
    return row[0],*map(F,row[1:])

def offdiag(k,length):
    m,_,_,_,_,_,peak=config(k)
    scale,cut,ex=EXCESS[k]
    a=F(m,10**6)*peak*length*(length-1)
    b=F(m,1000*scale)*(cut*length+ex)*(length-1)
    return min(a,b)
