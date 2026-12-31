import WdCell

open Finset
namespace BinaryDictionary

def unitSize (k h : ℕ) := 2^(k-6-2*length h)

theorem high_block {s d h k n w : ℕ} (hh : h≤d) (hk : s+d ≤ k)
    (hd : Dictionary h d w) (hw : n/2^s%2^d=w) : Dictionary h k n := by
  intro a ha
  obtain ⟨j,hj,he⟩ := hd a ha
  have hm : 2^j*2^h ∣ 2^d := by
    rw [←pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  refine ⟨s+j,by omega,?_⟩
  rw [pow_add,←Nat.div_div_eq_div_mul,←Nat.mod_mul_right_div_self,
     ←Nat.mod_mod_of_dvd (n/2^s) hm, hw,Nat.mod_mul_right_div_self,he]

theorem high_many {k h n : ℕ} (hk : 2*length h + 6 ≤ k) (hn : 2^k ≤ n)
    (C : Finset ℕ) (hc : ∀ w ∈ C, w < 2^(length h) ∧ Dictionary h (length h) w) :
    ∃ a b : ℕ, a<b ∧ b≤unitSize k h ∧ unitSize k h≤2*(b-a) ∧
      ∃ J : Finset ℕ, J.card=C.card*C.card ∧
        ∀ j ∈ J, ∀ u ∈ Ico a b,
          let p := unitSize k h*j+u
          p ∈ Ico (2^k/4) (2^k/2) ∧ Dictionary h k p ∧ Dictionary h k (n-p) := by
  let D := length h
  let M := 2^D
  let s := k-6-2*D
  let U := 2^s
  have hu : 0<U := Nat.two_pow_pos _
  have hm : 0<M := Nat.two_pow_pos _
  have he : U*(64*(M*M)) = 2^k := by
    unfold U M
    rw [show 64=2^6 by decide,←pow_add,←pow_add,←pow_add]
    congr 1
    unfold s D
    omega
  obtain ⟨a,b,r,ha,hb,hw,hr,hf⟩ := frame hu (he.trans_le hn) (Nat.mul_pos hm hm)
  obtain ⟨J,hj,hcard,hc'⟩ := interval_indices hr C (fun w hw => (hc w hw).1)
  refine ⟨a,b,ha,hb,hw,J,hcard,?_⟩
  intro j hJ u hux
  obtain ⟨v,hv,hn'⟩ := hf u hux
  have ht : u<U := (mem_Ico.mp hux).2.trans_le hb
  obtain ⟨hp,hq⟩ := hc' j hJ
  obtain ⟨hl,hy⟩ := mem_Ico.mp (hj hJ)
  have hd : h≤D := by unfold D length; have := Nat.two_pow_pos h; omega
  change U*j+u ∈ _ ∧ Dictionary h k (U*j+u) ∧ Dictionary h k (n-(U*j+u))
  refine ⟨?_,high_block hd (s:=s) (by unfold s D;omega) (hc _ hp).2 ?_,
    high_block hd (s:=s+D) (by unfold s D;omega) (hc _ hq).2 ?_⟩
  · have h1 := Nat.mul_le_mul_left U hl
    have h2 := Nat.mul_le_mul_left U hy
    rw [Nat.mul_left_comm U 24] at h1
    rw [Nat.mul_succ,Nat.mul_left_comm U 25] at h2
    rw [Nat.mul_left_comm U 64] at he
    rw [mem_Ico]
    omega
  · change (U*j+u)/U%M=j%M
    rw [add_comm,Nat.add_mul_div_left _ _ hu,Nat.div_eq_of_lt ht,zero_add]
  · have hx : U*j≤U*r := Nat.mul_le_mul_left _ (by omega)
    have eq : n-(U*j+u)=v+U*(r-j) := by rw [Nat.mul_sub];omega
    rw [eq,pow_add,←Nat.div_div_eq_div_mul]
    change (v+U*(r-j))/U/M%M=(r-j)/M%M
    rw [Nat.add_mul_div_left _ _ hu,Nat.div_eq_of_lt hv,zero_add]

theorem cells_disjoint {U a b i j : ℕ} (hb : b ≤ U) (hij : i<j) :
    U*i+b ≤ U*j+a := by
  have h := Nat.mul_le_mul_left U hij
  rw [Nat.mul_succ] at h
  omega

end BinaryDictionary

#print axioms BinaryDictionary.high_block
#print axioms BinaryDictionary.high_many
#print axioms BinaryDictionary.cells_disjoint
