import JTransfer

open Finset Filter Real
open scoped Classical
noncomputable section
namespace ShiftBatch

def sparse (P : ℕ → Prop) (α : ℝ) := ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
  (((Icc 4 X).filter (fun n => Even n ∧ ¬ P n)).card:ℝ) ≤ K*(X:ℝ)^α

def priced (n : ℕ) :=
  let R := (Ico 2 n).filter fun x => ∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)
  let B := R.filter fun x => ¬ x.Prime ∧ (n-x).Prime
  let F (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
    (((B ×ˢ B).filter (fun uv => uv.1+a = uv.2+c)).card:ℝ)
  ∃ A : Finset ℕ, (∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n ∧
    (n:ℝ)*F A ≤ 6352452/1000000*((A.card:ℝ)*Y n)^2

def fifth (n : ℕ) :=
  let D := (range n).filter fun p => p.Prime ∧ n < 3*p ∧ 3*p < 2*n ∧ 1 < n-p ∧ n < (n-p).minFac^5
  let s := (D.card:ℝ)
  let u := Y n / 3
  0 < s ∧ s ≤ 311/100*u ∧ 999/1000*u ≤ ((D.filter fun p => (n-p).Prime).card:ℝ) ∧
    (∑ p ∈ D, (ArithmeticFunction.liouville (n-p):ℝ)) ≤ (2/5-1/25)*s

def PriceInput := ∀ ε : ℝ, 0 < ε → sparse priced (1/3+ε)
def FifthInput := ∀ θ : ℝ, 1/3 < θ → sparse fifth θ

lemma combine {n : ℕ} (h : priced n) (t : fifth n) : good n := by
  constructor
  · obtain ⟨A,ha,hb,hh⟩ := h
    refine ⟨A,⟨ha,hb⟩,?_⟩
    simpa only [price,bad,filter_filter] using hh
  · have ht := t.2.2.1
    apply le_trans (b:=999/1000*(Y n/3)) (by linarith)
    apply ht.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hx,hq⟩ := mem_filter.mp hp
    obtain ⟨hi,ha,hb,hc,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hi,ha,hb,hc,hq⟩

lemma good_bound (hp : PriceInput) (hf : FifthInput) {θ : ℝ} (ht : 1/3 < θ) :
    sparse good θ := by
  have hw := hp (θ-1/3) (by linarith)
  rw [add_sub_cancel] at hw
  obtain ⟨A,ha,he⟩ := hw
  obtain ⟨B,hb,hg⟩ := hf θ ht
  refine ⟨A+B,by positivity,?_⟩
  intro X hx
  let E (P : ℕ → Prop) := (Icc 4 X).filter fun n => Even n ∧ ¬ P n
  have hh : E good ⊆ E priced ∪ E fifth := by
    intro n hn
    obtain ⟨hi,hn,hu⟩ := mem_filter.mp hn
    by_cases h : priced n
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hn,fun hh => hu (combine h hh)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,hn,h⟩)
  rw [add_mul]
  apply le_trans _ (add_le_add (he X hx) (hg X hx))
  exact_mod_cast (card_le_card hh).trans (card_union_le _ _)

def regular (n : ℕ) (S : Finset ℕ) := S.filter fun i => good (n+2*i)

lemma discarded (hp : PriceInput) (hf : FifthInput) {θ : ℝ} (ht : 1/3 < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≥ 4, Even n → ∀ S ⊆ Icc 1 (n/8),
      ((S \ regular n S).card:ℝ) ≤ K*(n:ℝ)^θ := by
  obtain ⟨A,ha,he⟩ := good_bound hp hf ht
  refine ⟨A*2^θ,by positivity,?_⟩
  intro n hn hn' S hs
  have h := he (2*n) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_rpow (by norm_num) (by positivity),← mul_assoc] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun i => n+2*i)
  · intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    have := (mem_Icc.mp (hs hi)).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by change 4 ≤ n+2*i; omega,by change n+2*i ≤ 2*n; omega⟩,hn'.add (even_two_mul _),
      fun h => hj (mem_filter.mpr ⟨hi,h⟩)⟩
  · intro i hi j hj heq
    change n+2*i=n+2*j at heq
    omega

theorem arbitrary (hp : PriceInput) (hf : FifthInput) {ε : ℝ} (hε : 0 < ε) :
    Late fun n => ∀ S ⊆ Icc 1 (n/8), (n:ℝ)^(1/3+ε:ℝ) ≤ S.card →
      let J := regular n S
      S.card ≤ 2*J.card ∧ ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ δ n*J.card →
        (δ n)^k * J.card.choose k ≤ ((qualifying n k J).card:ℝ) ∧ Batch n k J := by
  obtain ⟨K,hK,h⟩ := discarded hp hf (θ:=1/3+ε/2) (by linarith)
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (popular.and (hg.eventually_ge_atTop (2*K)))
  refine ⟨max N 4,by omega,?_⟩
  intro n hn he S hs hb J
  obtain ⟨hy,hu⟩ := hN n (by omega)
  constructor
  · have hx := h n (by omega) he S hs
    have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have hr := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ (n:ℝ)^(1/3+ε/2:ℝ) by positivity)
    rw [← rpow_add hn0,show ε/2+(1/3+ε/2) = 1/3+ε by ring] at hr
    have hd : S.card = (S \ J).card+J.card :=
      (card_sdiff_add_card_eq_card (show J ⊆ S from filter_subset _ _)).symm
    change ((S \ J).card:ℝ) ≤ _ at hx
    have hh : (S.card:ℝ) ≤ 2*(J.card:ℝ) := by
      linarith only [hx,hr,hb,show (S.card:ℝ) = (S \ J).card+(J.card:ℝ) by exact_mod_cast hd]
    exact_mod_cast hh
  · apply hy
    intro i hi
    obtain ⟨hi,_,hr⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hs hi)
    exact ⟨hl,by omega,hr⟩

end ShiftBatch
