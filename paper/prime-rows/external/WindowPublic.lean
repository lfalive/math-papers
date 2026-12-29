import WindowDictionary
import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp

namespace PrimeRows.Amplifier
theorem sharp_sieve : Sharp :=
  by
    intro H Y hh hy a
    have h := Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp H Y hh hy a
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr (by ext; simp [units])
    intro k _
    rfl

theorem universal : Claim := dictionary sharp_sieve

#print axioms sharp_sieve
#print axioms universal
#print Claim
end PrimeRows.Amplifier
