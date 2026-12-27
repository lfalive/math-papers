import OFirst
import OTwice

namespace PrimeLaw.OddPairs

variable {f g : ℕ → ℂ} {b : Bool}

lemma Match.small (R : Match f g b) (d : ℕ) (hd : 0 < d) (hd' : d ≤ 4) :
    f d = g d := R.base _ hd (by omega)

/-- The same scale will not work in all branches. -/
theorem matching_sum (R : Match f g b) {l j : ℕ} (hl : l.Prime) (hj : 2 ≤ j)
    (hn : 10000 < l^j) :
    ∃ p q u d : ℕ, p.Prime ∧ q.Prime ∧ 2 < q ∧ q < p ∧
      p+q = d*l^j*u ∧ u.Coprime (2*l^j) ∧ Good u ∧ (Good (p-q) ∨ f (p-q) = g (p-q)) ∧
      d.Coprime (l^j) ∧ g d ≠ 0 ∧ u.Coprime d ∧ 0 < d ∧ d ≤ 4 := by
  by_cases h : l^j%2 = 1 ∧ g 4 = 0
  · obtain ⟨p,q,u,hp,hq,ho,_,ht,_,he,hc,hg,hd⟩ := twice_large hl hj hn h.1 0
    have h4 := (R.small 4 (by decide) le_rfl).trans h.2
    have heq : f (p-q) = g (p-q) := by
      have hco := four_coprime ((p-q)/4) (by omega)
      rw [show p-q = 4*((p-q)/4) by omega,R.left.mult _ _ hco,R.right.mult _ _ hco,
        h4,h.2,zero_mul,zero_mul]
    exact ⟨p,q,u,2,hp,hq,ho,ht,he,hc,hg,.inr heq,two_coprime _ h.1,
      R.nz.resolve_right (not_not.mpr h.2),hc.of_dvd_right (dvd_mul_right _ _),by decide,by decide⟩
  obtain ⟨q,hq,ho,hs,hne⟩ : ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ 5 ∧ q ≠ l := by
    by_cases h₀ : l = 3
    · exact ⟨5,by decide,by decide,by decide,by omega⟩
    · exact ⟨3,by decide,by decide,by decide,by omega⟩
  have hy : q ≤ scale (l^j)*l^j := by unfold scale; split <;> omega
  obtain ⟨p,u,hp,_,ht,he,hc,hg,hd⟩ := Sift.lift_large hl hj hq ho hne hy 0
  refine ⟨p,q,u,_,hp,hq,ho,ht,he,hc,hg,.inl hd,?_⟩
  unfold scale
  split
  · simp [R.right.unit]
  · have hh : l^j%2=1 := by omega
    exact ⟨four_coprime _ hh,fun e => h ⟨hh,e⟩,
      (hc.of_dvd_right (dvd_mul_right _ _)).pow_right 2,by decide,le_rfl⟩

theorem Match.agree (R : Match f g b) : ∀ n : ℕ, 0 < n → f n = g n := by
  have all := onPrimes Sift.prime_step R
  have good : ∀ v : ℕ, Good v → f v = g v :=
    fun _ hv => onGood R hv (fun p hp _ => all p hp)
  intro x hx
  apply agreeOnFactors R.left R.right hx
  intro l j hl hj _
  by_cases hj' : j = 1
  · rw [hj',pow_one]
    exact all l hl
  by_cases h : l^j ≤ 10000
  · exact firstBlock R _ (pow_pos hl.pos _) h
  obtain ⟨p,q,u,d,hp,hq,ho,hlt,hs,hc,hu,hd,hcp,hnz,hud,d0,d4⟩ :=
    matching_sum (j:=j) R hl (by omega) (by omega)
  have hd' : f (p-q) = g (p-q) := hd.elim (good _) id
  have ht := atSum R.left R.right hp hq ho hlt (all p hp) (all q hq) hd'
  rw [hs,mul_comm _ u] at ht
  have hc₂ : u.Coprime 2 := hc.of_dvd_right (dvd_mul_right _ _)
  have hcn := hc.of_dvd_right (dvd_mul_left _ _)
  have hodd : u%2 = 1 := by obtain ⟨k,hk⟩ := Nat.coprime_two_left.mp hc₂.symm; omega
  have hprod := remove R.left R.right (hud.mul_right hcn) (good u hu) (R.odd u hodd) ht
  exact remove R.left R.right hcp (R.small d d0 d4) hnz hprod

end PrimeLaw.OddPairs
