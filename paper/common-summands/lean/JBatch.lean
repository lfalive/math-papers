import JLarge
import JRadius
import JMass
import JSelect

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ShiftBatch

def kept (n i : ℕ) := (C (n+2*i)).filter fun x => ¬ (n-x).Prime

lemma few : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 1 ≤ i → 8*i ≤ n →
    ((Triple.rows n i).card:ℝ) ≤ M n := by
  filter_upwards [radii,overhead_small] with n hh hg i hi ht
  obtain ⟨hn,hl,hz,hu,hr,ha⟩ := hh
  have hw := Triple.rows_cap hn hl hz hu hr ha ht hi
  have hp : 0 < log n := by linarith
  have hv : 0 ≤ (4*96^3*overhead n^3)*n := by unfold overhead; positivity
  unfold M
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hw,hv,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) n)]

lemma left {n i : ℕ} (hi : 8*i ≤ n) (hn : 60 ≤ n) {x : ℕ}
    (hx : x ∈ C (n+2*i)) : 1 < n-x ∧ x.Prime ∧ (n+2*i-x).Prime := by
  obtain ⟨_,hp,_,hh,hq⟩ := mem_filter.mp hx
  exact ⟨by omega,hp,hq⟩

lemma coprime_shift {n i x : ℕ} (hi : 8*i ≤ n) (hn : 60 ≤ n) (ht : 1 ≤ i)
    (hx : x ∈ C (n+2*i)) : (n-x).Coprime (2*i) := by
  obtain ⟨hl,_,hq⟩ := left hi hn hx
  apply Nat.coprime_self_add_right.mp
  rw [show n-x+2*i = n+2*i-x by omega]
  exact (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < n-x) (by omega))).symm

def Shared (n : ℕ) (T V : Finset ℕ) : Prop :=
  ∀ x ∈ V, 1 < n-x ∧ ¬ (n-x).Prime ∧ (n-x).Coprime (2 * ∏ i ∈ T, i) ∧
    ∀ i ∈ T, x ∈ C (n+2*i)

def Rich (n i : ℕ) : Prop := 999/3000*Y (n+2*i) ≤ ((C (n+2*i)).card:ℝ)

def Batch (n k : ℕ) (J : Finset ℕ) : Prop :=
  ∃ T ⊆ J, T.card = k ∧ ∃ V ⊆ n.primesLE, V.Nonempty ∧
    δ n ^ (k-1)*M n ≤ (V.card:ℝ) ∧ Shared n T V

def qualifying (n k : ℕ) (J : Finset ℕ) :=
  (J.powersetCard k).filter fun T => ∃ V ⊆ n.primesLE, V.Nonempty ∧
    δ n ^ (k-1)*M n ≤ (V.card:ℝ) ∧ Shared n T V

theorem popular : ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ,
    (∀ i ∈ J, 1 ≤ i ∧ 8*i ≤ n ∧ Rich n i) →
    ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ δ n*J.card →
      (δ n)^k * J.card.choose k ≤ ((qualifying n k J).card:ℝ) ∧
      Batch n k J := by
  filter_upwards [eventually_ge_atTop 60,prime_cap,few] with n hn hp hf J hJ k hk ht
  obtain ⟨hd,hm,hb⟩ := cap n (by omega) hp
  have hj : (0:ℝ) < J.card := pos_of_mul_pos_right
    ((show (0:ℝ) < k by exact_mod_cast hk).trans_le ht) hd.le
  have hs (i) (hi : i ∈ J) : kept n i ⊆ n.primesLE := by
    intro x hx
    obtain ⟨hl,hx',_⟩ := left (hJ _ hi).2.1 hn (mem_filter.mp hx).1
    exact Nat.mem_primesLE.mpr ⟨by omega,hx'⟩
  have hr (i) (hi : i ∈ J) : 4*M n ≤ ((kept n i).card:ℝ) := by
    obtain ⟨hi,hu,hq⟩ := hJ _ hi
    have hw := gain (by omega) hu hq
    have hx : ((Triple.rows n i).card:ℝ) + (kept n i).card = (C (n+2*i)).card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=C (n+2*i)) (fun x => (n-x).Prime)
    linarith only [hx,hw,hf i hi hu]
  have he : k-1+1=k := by omega
  have hv : ((k-1:ℕ):ℝ)+1 ≤ δ n * J.card := by
    simpa only [← Nat.cast_add_one,he] using (show ((k-1+1:ℕ):ℝ) ≤ δ n * J.card by rw [he]; exact ht)
  have all_sets (T V : Finset ℕ) (hT : T ⊆ J) (hc : T.card = k) (hV : V ⊆ n.primesLE)
      (hl : δ n ^ (k-1)*M n ≤ (V.card:ℝ))
      (hh : ∀ x ∈ V, ∀ i ∈ T, x ∈ kept n i) : T ∈ qualifying n k J := by
    have hnV : V.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl))
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hT,hc⟩,V,hV,hnV,hl,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    have hs' (j) (hj : j ∈ T) := (mem_filter.mp (hh x hx j hj)).1
    have cop (j) (hj : j ∈ T) := coprime_shift (hJ j (hT hj)).2.1 hn (hJ j (hT hj)).1 (hs' j hj)
    refine ⟨(left (hJ i (hT hi)).2.1 hn (hs' i hi)).1,(mem_filter.mp (hh x hx i hi)).2,
      Nat.Coprime.mul_right ((cop i hi).of_dvd_right (dvd_mul_right 2 i)) ?_,hs'⟩
    exact Nat.coprime_prod_right_iff.mpr fun j hj => (cop j hj).of_dvd_right (dvd_mul_left j 2)
  constructor
  · have has := frequency n.primesLE J (kept n) (δ n) (M n) (k-1) hj hd hm hs hr hb hv
    rw [he] at has
    apply has.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro T hT
    obtain ⟨hT,hl⟩ := mem_filter.mp hT
    obtain ⟨hs',hc⟩ := mem_powersetCard.mp hT
    exact all_sets T (meets n.primesLE (kept n) T) hs' hc (filter_subset _ _) hl
      (fun _ hx => (mem_filter.mp hx).2)
  obtain ⟨T,hT,hc,V,hV,hl,hh⟩ := common n.primesLE J (kept n) (δ n) (M n)
    (k-1) hj hd hm hs hr hb hv
  exact ⟨T,hT,hc.trans he,(mem_filter.mp (all_sets T V hT (hc.trans he) hV hl hh)).2⟩

theorem many : ∀ᶠ n : ℕ in atTop, ∀ J : Finset ℕ,
    (∀ i ∈ J, 1 ≤ i ∧ 8*i ≤ n ∧ Rich n i) →
    ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ δ n*J.card → Batch n k J := by
  filter_upwards [popular] with n hn J hJ k hk ht
  exact (hn J hJ k hk ht).2

/-- Uniform in the modulus, the index set and the number of distinct translates. -/
theorem short_batch : ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (q:ℝ)^30 ≤ n → ∀ J : Finset ℕ,
    H n ≤ 2*q*J.card → (∀ i ∈ J, i ∈ Icc 1 (H n) ∧ Rich n i) →
    ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) → Batch n k J := by
  filter_upwards [many,quota,short] with n hm hh hs q hq J hj hi k hk ht
  apply hm J _ k hk (ht.trans (hh q _ hq hj))
  intro i hh'
  obtain ⟨hw,hr⟩ := hi _ hh'
  obtain ⟨hl,hu⟩ := mem_Icc.mp hw
  exact ⟨hl,by have := hs.2; omega,hr⟩

end ShiftBatch
