import ColourSieve

namespace FiveColours

def cap (k i j : ℕ) : ℕ :=
  if i = j then
    if k=16 then 105 else if k=17 then 191 else if k=18 then (if i=4 then 354 else 367) else 670
  else
    if k=16 then 223 else if k=17 then 408 else if k=18 then 756 else 1383

def size (k : ℕ) : ℕ :=
  if k=16 then 6 else if k=17 then 7 else if k=18 then 9 else 10

def gain (k i j : ℕ) (bonus : Bool) : ℕ :=
  if bonus && k = 18 && i=4 && j=4 then 366 else cap k i j

def misses : Finset ℕ := {453668,460808,482938}

namespace Sieve

def modStripe (r : ℕ) := stripe 105 18 <<< (21*r)

def smallMask (k i j : ℕ) :=
  wideMask &&& ((1 <<< (21 * (2^k/2))) - 1) &&& (modStripe i ||| modStripe j)

def slots (k r : ℕ) :=
  (stripe 42 (k-1) <<< (21*2^k)) &&& modStripe r

def countCheck (k i j : ℕ) :=
  let selected := slots k ((i+j)%5)
  let z := smallMask k i j * wideMask + stripe 21 21 * (1048576-cap k i j)
  ((z >>> 20) &&& selected) == selected

def cut := (1 <<< (21*453668)) ||| (1 <<< (21*460808)) ||| (1 <<< (21*482938))

def extraCheck :=
  let selected := slots 18 3 ^^^ cut
  let z := smallMask 18 4 4 * wideMask + stripe 21 21 * (1048576-366)
  ((z >>> 20) &&& selected) == selected

def codes : List (ℕ × ℕ) :=
  [(1,1),(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]

def checkBand (k : ℕ) := codes.all fun ij ↦ countCheck k ij.1 ij.2

end Sieve
end FiveColours
