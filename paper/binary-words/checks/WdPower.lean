import WdMany
import WdString

open Finset
namespace BinaryDictionary

theorem many_prints (h : ℕ) (hh : 160≤h) :
    ∃ C : Finset ℕ, 2^(24*2^(h-6)) ≤ C.card ∧
      ∀ w ∈ C, w < 2^(length h) ∧ Dictionary h (length h) w := by
  let s := 2^(h-6)
  let M := 32*s
  have hm : 0<M := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have he : 2^h = 2*M := by
    unfold M s
    rw [←mul_assoc,show 2*32=2^6 by decide,←pow_add,show 6+(h-6)=h by omega]
  have hd : 2^(h-1) = M := by
    unfold M s
    rw [show 32=2^5 by decide,←pow_add,show 5+(h-6)=h-1 by omega]
  let f := fun A => (print_exists hm A).choose
  have hf (A) : f A < 2^(2*M)*M ∧ Printout M A (f A) :=
    (print_exists hm A).choose_spec
  refine ⟨(successful M).image f,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact density_count (Nat.pow_le_pow_right (by decide) (by omega))
    intro A ha B hb e
    exact print_unique hm ha hb (hf A).2 (by rw [e]; exact (hf B).2)
  · intro w hw
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hw
    exact ⟨by rw [length,pow_add,he,hd];exact (hf A).1,read_all h he (by omega) ha (hf A).2⟩

theorem high_exponents {k h : ℕ} (hh : 160≤h) (hk : 64*2^h ≤ k) :
    2*length h+7 ≤ k ∧
    974*k ≤ 1000*(k-6-2*length h-1+24*2^(h-6)) := by
  have he : 64*2^(h-6)=2^h := by
    rw [show 64=2^6 by decide,←pow_add,show 6+(h-6)=h by omega]
  have := small_log (h:=h) (by omega)
  unfold length
  omega

set_option exponentiation.threshold 1024 in
/-- A family of disjoint cells of common integer length b-a in the
first summand. The number of cells is r² and the last inequality
certifies the total length divided by r in power scale. -/
theorem high_family {k n : ℕ} (hk : 2^166 ≤ k) (hn : 2^k≤n) :
    let h := Nat.log 2 k - 6
    ∃ a b r : ℕ, a<b ∧ b≤unitSize k h ∧ 0<r ∧
      (2^k)^974 ≤ ((b-a)*r)^1000 ∧
      ∃ J : Finset ℕ, J.card=r*r ∧
        ∀ j ∈ J, ∀ u ∈ Ico a b,
          let p := unitSize k h*j+u
          p ∈ Ico (2^k/4) (2^k/2) ∧ Dictionary h k p ∧ Dictionary h k (n-p) := by
  let h := Nat.log 2 k - 6
  have he : 166 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
  have hh : 160≤h := by unfold h;omega
  have ht : 64*2^h ≤ k := by
    rw [show 64=2^6 by decide,←pow_add,show 6+h=Nat.log 2 k by unfold h;omega]
    exact Nat.pow_log_le_self 2 (by omega)
  obtain ⟨hl,hp⟩ := high_exponents hh ht
  obtain ⟨C,hC,hc⟩ := many_prints h hh
  obtain ⟨a,b,ha,hb,hw,J,hj,hf⟩ := high_many (by omega) hn C hc
  refine ⟨a,b,C.card,ha,hb,lt_of_lt_of_le (Nat.two_pow_pos _) hC,?_,J,hj,hf⟩
  have hz : 2^(k-6-2*length h-1) ≤ b-a := by
    unfold unitSize at hw
    rw [show k-6-2*length h=(k-6-2*length h-1)+1 by omega,pow_succ] at hw
    omega
  rw [←pow_mul,mul_comm k 974]
  apply (Nat.pow_le_pow_right (by decide : 0<2) hp).trans
  rw [mul_comm 1000,pow_mul,pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hz hC) _

end BinaryDictionary

#print axioms BinaryDictionary.many_prints
#print axioms BinaryDictionary.high_exponents
#print axioms BinaryDictionary.high_family
