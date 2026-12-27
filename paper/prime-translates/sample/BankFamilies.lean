import DenseWindow

open Finset Real Filter
noncomputable section
namespace CoverBound

-- Double count the edges between consecutive levels of the subset lattice.
lemma step_sum (P : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℝ) :
    (∑ B ∈ P.powersetCard k, ∑ p ∈ P \ B, f (insert p B)) =
    ((k:ℝ)+1) * ∑ T ∈ P.powersetCard (k+1), f T := by
  have e : ((k:ℝ)+1) * ∑ T ∈ P.powersetCard (k+1), f T =
      ∑ T ∈ P.powersetCard (k+1), ∑ _p ∈ T, f T := by
    rw [mul_sum]
    apply sum_congr rfl
    intro T hT
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hT).2]
    push_cast
    rfl
  rw [e,sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨insert z.2 z.1,z.2⟩)
    (fun z _ => ⟨z.1.erase z.2,z.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨B,p⟩ hp
    obtain ⟨hB, hp⟩ := mem_sigma.mp hp
    obtain ⟨hb, hc⟩ := mem_powersetCard.mp hB
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hm hb, by
      change (insert p B).card = k+1
      rw [card_insert_of_notMem hn]; exact congrArg Nat.succ hc⟩,mem_insert_self _ _⟩
  · rintro ⟨T,p⟩ hp
    obtain ⟨hT,hm⟩ := mem_sigma.mp hp
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans ht, by
      rw [card_erase_of_mem hm,hc,Nat.add_sub_cancel]⟩,mem_sdiff.mpr ⟨ht hm,notMem_erase _ _⟩⟩
  · rintro ⟨B,p⟩ hp
    have h : p ∉ B := (mem_sdiff.mp (mem_sigma.mp hp).2).2
    simp [erase_insert h]
  · rintro ⟨T,p⟩ hp
    have h : p ∈ T := (mem_sigma.mp hp).2
    simp [insert_erase h]

def rest (E : ℕ → Finset ℕ) (U B : Finset ℕ) := U \ B.biUnion E

lemma rest_insert (E : ℕ → Finset ℕ) (U B : Finset ℕ) (p : ℕ) :
    rest E U (insert p B) = rest E U B \ E p := by
  ext n
  simp [rest]
  tauto

def deg (E : ℕ → Finset ℕ) (P : Finset ℕ) (n : ℕ) := (P.filter (fun p => n ∈ E p)).card

lemma count_hits (E : ℕ → Finset ℕ) (U P : Finset ℕ) :
    (∑ p ∈ P, ((U ∩ E p).card:ℝ)) = ∑ n ∈ U, (deg E P n:ℝ) := by
  have h (p : ℕ) : U ∩ E p = U.filter (fun x => x ∈ E p) := by ext; simp
  simp_rw [h,deg,← sum_boole (R:=ℝ)]
  rw [sum_comm]

lemma exp_small {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : exp x ≤ 1 + 2*x := by
  have h := (abs_le.mp (abs_exp_sub_one_sub_id_le (x:=x) (by rwa [abs_of_nonneg hx]))).2
  nlinarith

lemma contract {r : ℝ} (hr : 0 ≤ r) (hs : 4*r ≤ 1) :
    exp (-4*r) ≤ 1 - 2*r := by
  rw [show -4*r = -(4*r) by ring, exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (4*r)) (show 0 ≤ 1 - 2*r by linarith)
  nlinarith

lemma exp_step (E : ℕ → Finset ℕ) (S P : Finset ℕ) {r t : ℝ}
    (hr : 0 ≤ r) (hs : 4*r ≤ 1) (ht : 0 ≤ t)
    (hE : ∀ p ∈ P, t * (E p).card ≤ 1)
    (hd : ∀ n ∈ S, (deg E P n:ℝ) ≤ r * P.card) :
    (∑ p ∈ P, exp (-t * (S \ E p).card)) ≤
      P.card * exp (-(t * exp (-4*r)) * S.card) := by
  have total : (∑ p ∈ P, ((S ∩ E p).card:ℝ)) ≤ S.card * (r * P.card) := by
    rw [count_hits,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hd
  calc
    _ ≤ ∑ p ∈ P, exp (-t * S.card) * (1 + 2*t*((S ∩ E p).card:ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hc := Nat.cast_add (R:=ℝ) (S \ E p).card (S ∩ E p).card
      rw [card_sdiff_add_card_inter] at hc
      have hu : t * (S ∩ E p).card ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card inter_subset_right) ht).trans (hE p hp)
      rw [show -t * ((S \ E p).card:ℝ) = -t * S.card + t * (S ∩ E p).card by
        linear_combination t * hc, exp_add, mul_assoc 2]
      exact mul_le_mul_of_nonneg_left (exp_small (by positivity) hu) (exp_pos _).le
    _ ≤ P.card * (exp (-t * S.card) * (2*t*r*S.card + 1)) := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      have he := mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 2*t)
      rw [mul_left_comm (P.card:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith
    _ ≤ P.card * exp (-(t * exp (-4*r)) * S.card) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (contract hr hs) (by positivity : 0 ≤ t * S.card)]

theorem negative_moment (E : ℕ → Finset ℕ) (U P : Finset ℕ) (k : ℕ) {r t : ℝ}
    (hr : 0 ≤ r) (hs : 4*r ≤ 1) (hk : 2*k ≤ P.card)
    (ht : 0 ≤ t) (hE : ∀ p ∈ P, t * (E p).card ≤ 1)
    (hd : ∀ n ∈ U, 2 * (deg E P n:ℝ) ≤ r * P.card) :
    (∑ B ∈ P.powersetCard k, exp (-t * (rest E U B).card)) ≤
      (P.card.choose k:ℝ) * exp (-(t * exp (-4*r*k)) * U.card) := by
  induction k generalizing t with
  | zero => simp [rest]
  | succ k ih =>
    let s := t * exp (-4*r)
    have ht' : s ≤ t := mul_le_of_le_one_right ht (exp_le_one_iff.mpr (by linarith))
    have small := ih (by omega) (t:=s) (by unfold s; positivity)
      (fun p hp => (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)).trans (hE p hp))
    have step (B : Finset ℕ) (hB : B ∈ P.powersetCard k) :
        (∑ p ∈ P \ B, exp (-t * (rest E U (insert p B)).card)) ≤
        ((P.card - k:ℕ):ℝ) * exp (-s * (rest E U B).card) := by
      obtain ⟨hb,hc⟩ := mem_powersetCard.mp hB
      have hn : (P \ B).card = P.card-k := by rw [card_sdiff_of_subset hb,hc]
      simp_rw [rest_insert]
      rw [← hn]
      apply exp_step E _ _ hr hs ht (fun p hp => hE p (mem_sdiff.mp hp).1)
      intro n h
      have d : deg E (P \ B) n ≤ deg E P n :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      have e : (P.card:ℝ) ≤ 2*(P \ B).card := by
        rw [hn]; exact_mod_cast (show P.card ≤ 2 * (P.card-k) by omega)
      linarith [show (deg E (P \ B) n:ℝ) ≤ deg E P n by exact_mod_cast d,
        hd n (mem_sdiff.mp h).1, mul_le_mul_of_nonneg_left e hr]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
    rw [← step_sum P k (fun B => exp (-t * (rest E U B).card))]
    refine (sum_le_sum step).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)).trans_eq ?_
    have ch := Nat.choose_succ_right_eq P.card k
    have ce : ((P.card.choose (k+1)):ℝ) * (k+1:ℝ) =
        (P.card.choose k:ℝ) * ((P.card-k:ℕ):ℝ) := by exact_mod_cast ch
    have eq : t * exp (-4*r*((k+1:ℕ):ℝ)) = s * exp (-4*r*k) := by
      unfold s
      rw [mul_assoc t,← exp_add]
      push_cast
      ring_nf
    rw [eq,← mul_assoc,← mul_assoc, mul_comm ((P.card-k:ℕ):ℝ),
      mul_comm ((k:ℝ)+1),ce]

lemma trim (E : ℕ → Finset ℕ) (S P : Finset ℕ) {r D : ℝ}
    (hr : 0 < r) (hP : 0 < P.card) (hD : 4*D ≤ r*S.card)
    (hE : ∀ p ∈ P, ((E p).card:ℝ) ≤ D) :
    ∃ U ⊆ S, (S.card:ℝ) ≤ 2*U.card ∧ ∀ n ∈ U, 2 * (deg E P n:ℝ) ≤ r * P.card := by
  let U := S.filter fun n => 2 * (deg E P n:ℝ) ≤ r * P.card
  refine ⟨U,filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
  have he : ((S \ U).card:ℝ) * (r * P.card) ≤ 2 * (P.card * D) := by
    calc
      _ = ∑ _ ∈ S \ U, r * P.card := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ S \ U, 2 * (deg E P n:ℝ) := by
        apply sum_le_sum
        intro n h
        have := mem_sdiff.mp h
        exact le_of_not_ge fun e => this.2 (mem_filter.mpr ⟨this.1,e⟩)
      _ ≤ ∑ n ∈ S, 2 * (deg E P n:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← mul_sum, ← count_hits]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_le_sum fun p hp => le_trans
          (Nat.cast_le.mpr (card_le_card inter_subset_right)) (hE p hp)
  rw [card_sdiff_of_subset (show U ⊆ S from filter_subset _ _),
    Nat.cast_sub (card_filter_le _ _)] at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r * P.card)
  linarith [mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℝ) P.card)]

-- The conclusion also applies to any subfamily with small residual sets.
theorem family_bound (E : ℕ → Finset ℕ) (S P : Finset ℕ) {F : Finset (Finset ℕ)}
    {k : ℕ} {r D t L : ℝ}
    (hr : 0 < r) (hs : 4*r ≤ 1) (hP : 0 < P.card) (hk : 2*k ≤ P.card)
    (ht : 0 ≤ t) (hD : 4*D ≤ r*S.card) (htD : t*D ≤ 1)
    (hE : ∀ p ∈ P, ((E p).card:ℝ) ≤ D)
    (hl : 4*L ≤ S.card * exp (-4*r*k))
    (hf : F ⊆ P.powersetCard k)
    (hF : ∀ B ∈ F, ((rest E S B).card:ℝ) ≤ L) :
    (F.card:ℝ) ≤ P.card.choose k * exp (-t*L) := by
  obtain ⟨U,hu,hc,hd⟩ := trim E S P hr hP hD hE
  have he := negative_moment E U P k hr.le hs hk ht
    (fun p hp => (mul_le_mul_of_nonneg_left (hE p hp) ht).trans htD) hd
  have hm : 2*L ≤ U.card * exp (-4*r*k) := by
    linarith [mul_le_mul_of_nonneg_right hc (exp_pos (-4*r*k)).le]
  apply le_of_mul_le_mul_right _ (exp_pos (-t*L))
  calc
    _ = ∑ _ ∈ F, exp (-t*L) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ B ∈ F, exp (-t * (rest E U B).card) := by
      apply sum_le_sum
      intro B hb
      have incl : rest E U B ⊆ rest E S B := fun _ h =>
        mem_sdiff.mpr ⟨hu (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        ((Nat.cast_le.mpr (card_le_card incl)).trans (hF B hb)) (by linarith))
    _ ≤ ∑ B ∈ P.powersetCard k, exp (-t * (rest E U B).card) :=
      sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := by
      rw [mul_assoc,← exp_add]
      refine he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
      linarith [mul_le_mul_of_nonneg_left hm ht]

end CoverBound

namespace PrimePairSieve
namespace Banks
open CoverBound
open scoped Classical

def shifts (X p : ℕ) := (3*X).primesLE.image (fun q => p+q)

def miss (X : ℕ) (B : Finset ℕ) :=
  (Ioc (2*X) (3*X)).filter (fun n => Even n ∧ ∀ p ∈ B, ¬(n-p).Prime)

def targets (X : ℕ) := (Ioc (2*X) (3*X)).filter Even

lemma targets_size {X : ℕ} (hx : 3 ≤ X) : 1/3 * (X:ℝ) ≤ (targets X).card := by
  have h : (Ioc 0 (X/2)).card ≤ (targets X).card := by
    apply card_le_card_of_injOn (fun i => 2*(X+i))
    · intro i hi
      obtain ⟨a,b⟩ := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,even_two_mul _⟩
    · intro i _ j _ e
      dsimp at e
      omega
  rw [Nat.card_Ioc] at h
  have h' : (X:ℝ) ≤ 3 * (targets X).card :=
    by exact_mod_cast (show X ≤ 3 * (targets X).card by omega)
  linarith

lemma rest_miss {X : ℕ} {S B : Finset ℕ} (hs : S ⊆ targets X) :
    rest (shifts X) S B ⊆ miss X B := by
  intro n hn
  obtain ⟨h,ha⟩ := mem_sdiff.mp hn
  obtain ⟨hi,he⟩ := mem_filter.mp (hs h)
  refine mem_filter.mpr ⟨hi,he,?_⟩
  intro p hp hq
  have := hq.pos
  have hi' := (mem_Ioc.mp hi).2
  exact ha (mem_biUnion.mpr ⟨p,hp,mem_image.mpr
    ⟨n-p,Nat.mem_primesLE.mpr ⟨by omega,hq⟩,by omega⟩⟩)

def level (c K : ℝ) := exp (-(100/c)*K)

lemma scale {c K x y z : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hx : 0 < x)
    (hy : y ≤ K*x) (hz : 0 ≤ z) :
    4*(z*level c K) ≤ c*z * exp (-4*(24/c/x)*y) := by
  have le : 4/c ≤ exp (4/c*K) := by
    have h := mul_le_mul_of_nonneg_left hK (show 0 ≤ 4/c by positivity)
    linarith [add_one_le_exp (4/c*K)]
  have he : 4*exp (-(4/c*K)) ≤ c := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀' hc).mp le
  have ht : 4/c*K - 100/c*K ≤ -4*(24/c/x)*y := by
    have e := mul_le_mul_of_nonneg_left hy (show 0 ≤ 4*(24/c/x) by positivity)
    rw [show 4*(24/c/x)*(K*x) = 96/c*K by field_simp;ring] at e
    simp only [div_eq_mul_inv] at *
    linarith
  unfold level
  rw [show -(100/c)*K = -(4/c*K) + (4/c*K - 100/c*K) by ring,exp_add]
  refine le_trans (b:=4*exp (-(4/c*K)) * z * exp (4/c*K - 100/c*K)) (by exact le_of_eq (by ring)) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right he hz)
    (exp_le_exp.mpr ht) (exp_pos _).le (by positivity)

theorem tail_on {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → ∀ (P S : Finset ℕ) (k : ℕ),
      0 < P.card → 2*k ≤ P.card → (k:ℝ) ≤ K*log X → c*X ≤ (S.card:ℝ) →
      ∀ F ⊆ P.powersetCard k,
        (∀ B ∈ F, ((rest (shifts X) S B).card:ℝ) ≤ X * level c K) →
        (F.card:ℝ) ≤ P.card.choose k * (X:ℝ)^(-(level c K)/6) := by
  have h : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (4 * (24/c))),
    eventually_ge_atTop 2,count_large] with X hx hX hn K hk P S k hp hpk hlt hs F hf hF
  have xp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have lp : 0 < log X := lt_of_lt_of_le (by positivity) hx
  let r := 24/c/log X
  let t := log X / (6*X)
  let D := 6*(X:ℝ)/log X
  have hr : 0 < r := by unfold r; positivity
  have rs : 4*r ≤ 1 := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ lp,one_mul]
    exact hx
  have ht : 0 < t := by unfold t; positivity
  have d : 4 * D ≤ r * S.card := by
    refine le_trans (b:=r*(c*X)) ?_ (mul_le_mul_of_nonneg_left hs hr.le)
    exact le_of_eq (by unfold r D;field_simp;ring)
  have e (p : ℕ) (_ : p ∈ P) : ((shifts X p).card:ℝ) ≤ D :=
    (Nat.cast_le.mpr card_image_le).trans ((le_div_iff₀ lp).mpr hn)
  have lim : 4 * (X * level c K) ≤ (S.card:ℝ) * exp (-4*r*k) :=
    (scale hc hk lp hlt xp.le).trans (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
  have eq : (X:ℝ)^(-(level c K)/6) = exp (-t*(X * level c K)) := by
    rw [Real.rpow_def_of_pos xp]
    congr 1
    unfold t
    field_simp
  rw [eq]
  refine family_bound (shifts X) S P hr rs hp hpk ht.le d ?_ e lim hf hF
  exact le_of_eq (by unfold t D;field_simp)

def exceptional (X : ℕ) (K : ℝ) (P : Finset ℕ) (k : ℕ) :=
  (P.powersetCard k).filter fun B => ((miss X B).card:ℝ) < X * exp (-300*K)

theorem almost_all_banks :
    ∀ᶠ X : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → ∀ (P : Finset ℕ) (k : ℕ),
      0 < P.card → 2*k ≤ P.card → (k:ℝ) ≤ K*log X →
      ((exceptional X K P k).card:ℝ) ≤
        P.card.choose k * (X:ℝ)^(-exp (-300*K)/6) := by
  filter_upwards [tail_on (c:=1/3) (by norm_num),eventually_ge_atTop 3]
    with X h hx K hk P k hP hkP hlt
  have eq : exp (-300*K) = level (1/3) K := by norm_num [level]
  rw [eq]
  apply h K hk P (targets X) k hP hkP hlt (targets_size hx) _ (filter_subset _ _)
  intro B hB
  have he := (mem_filter.mp hB).2
  rw [eq] at he
  exact (Nat.cast_le.mpr (card_le_card (rest_miss (Subset.refl _)))).trans he.le

def abundantMiss (X : ℕ) (B : Finset ℕ) := (miss X B).filter (Abundant X)

def exceptionalRich (X : ℕ) (K : ℝ) (P A : Finset ℕ) (k : ℕ) :=
  (P.powersetCard k).filter fun B =>
    ((abundantMiss X (A ∪ B)).card:ℝ) < X * level density K

theorem abundant_banks :
    ∀ᶠ X : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → ∀ (P A : Finset ℕ) (k : ℕ),
      0 < P.card → 2*k ≤ P.card → (k:ℝ) ≤ K*log X →
      (A.card:ℝ) ≤ density * log X / 6 →
      ((exceptionalRich X K P A k).card:ℝ) ≤
        P.card.choose k * (X:ℝ)^(-level density K/6) := by
  filter_upwards [tail_on density_pos,winner_count,eventually_ge_atTop 8]
    with X h hc hx K hk P A k hP hkP hlt ha
  apply h K hk P (winners X A) k hP hkP hlt (hc A ha) _ (filter_subset _ _)
  intro B hB
  have sub : winners X A ⊆ targets X := by
    intro n hn
    obtain ⟨lo,hi,he,_⟩ := winner_prop hx hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,he⟩
  have inc : rest (shifts X) (winners X A) B ⊆ abundantMiss X (A ∪ B) := by
    intro n hn
    obtain ⟨hi,he,hb⟩ := mem_filter.mp (rest_miss sub hn)
    obtain ⟨_,_,_,hr,hA⟩ := winner_prop hx (mem_sdiff.mp hn).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he,?_⟩,hr⟩
    intro p hp
    exact (mem_union.mp hp).elim (hA p) (hb p)
  exact (Nat.cast_le.mpr (card_le_card inc)).trans (mem_filter.mp hB).2.le

theorem fraction_vanishes {K ε : ℝ} (hK : 1 ≤ K) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (P : Finset ℕ) (k : ℕ),
      0 < P.card → 2*k ≤ P.card → (k:ℝ) ≤ K*log X →
      ((exceptional X K P k).card:ℝ) < ε * (P.powersetCard k).card := by
  have he' : Tendsto (fun X : ℕ => (X:ℝ)^(-(exp (-300*K)/6))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [almost_all_banks,he'.eventually_lt_const he] with X h hx P k hp hk heq
  refine (h K hK P k hp hk heq).trans_lt ?_
  rw [card_powersetCard,mul_comm ε,neg_div]
  exact mul_lt_mul_of_pos_left hx (by exact_mod_cast Nat.choose_pos (show k ≤ P.card by omega))

theorem large_subbank :
    ∀ᶠ X : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → ∀ (P A : Finset ℕ) (k : ℕ),
      0 < P.card → 2*k ≤ P.card → (k:ℝ) ≤ K*log X →
      (A.card:ℝ) ≤ density * log X / 6 →
      ∃ B ⊆ P, B.card = k ∧ X * level density K ≤ ((abundantMiss X (A ∪ B)).card:ℝ) := by
  filter_upwards [abundant_banks,eventually_ge_atTop 2] with X h hx K hK P A k hp hk he ha
  have sm : (X:ℝ)^(-level density K / 6) < 1 := by
    have xp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    simpa only [rpow_zero] using rpow_lt_rpow_of_exponent_lt xp
      (show -level density K/6 < 0 by unfold level; have := exp_pos (-(100/density)*K);linarith)
  have hlt : (exceptionalRich X K P A k).card < (P.powersetCard k).card := by
    rw [card_powersetCard]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact (h K hK P A k hp hk he ha).trans_lt
      (mul_lt_of_lt_one_right (by exact_mod_cast Nat.choose_pos (show k ≤ P.card by omega)) sm)
  obtain ⟨B,hB,he'⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨B,(mem_powersetCard.mp hB).1,(mem_powersetCard.mp hB).2,
    le_of_not_gt fun hh => he' (mem_filter.mpr ⟨hB,hh⟩)⟩

#print axioms CoverBound.negative_moment
#print axioms CoverBound.family_bound
#print axioms almost_all_banks
#print axioms fraction_vanishes
#print axioms abundant_banks
#print axioms large_subbank

end Banks
end PrimePairSieve
