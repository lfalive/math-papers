import DenseWindow
open Finset Filter Real
noncomputable section
namespace PrimePairSieve

def stepPairs (X d : ℕ) := (medium (2*X) X).filter (fun p => p+d ∈ medium (2*X) X)

lemma step_bound {X d : ℕ} (hx : 2^32 ≤ X) (hd : 0 < d) :
    ((stepPairs X d).card:ℝ) * log X ^ 2 ≤ 786432 * X * loss d := by
  obtain ⟨Y,hy,h1,h2,h3⟩ := root_cut hx
  let f := fun q => q - d%q
  have hnd := hd.ne'
  have hq (q : ℕ) (h : q ∈ active Y d) : Allowed f q := by
    obtain ⟨_,pr,ge,l,u⟩ := active_rule hnd h
    change 0 < d%q at l
    change d%q < q at u
    exact ⟨pr,ge,Nat.sub_pos_of_lt u,Nat.sub_lt pr.pos l⟩
  have sub : stepPairs X d ⊆ range (2*X+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (medium_rule (mem_filter.mp hp).1).2.2)
  have avoid : ∀ p ∈ stepPairs X d, ∀ q ∈ active Y d, p%q ≠ 0 ∧ p%q ≠ f q := by
    intro p hp q eq
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨le,hpr,lq,_,lt⟩ := active_rule hnd eq
    have nd {r : ℕ} (hr : r ∈ medium (2*X) X) : ¬ q ∣ r := by
      obtain ⟨pr,gt,_⟩ := medium_rule hr
      intro dv
      have := (Nat.dvd_prime pr).mp dv
      omega
    refine ⟨fun h => nd a (Nat.dvd_of_mod_eq_zero h),?_⟩
    intro he
    apply nd b
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,he,show f q + d%q = q from Nat.sub_add_cancel lt.le,Nat.mod_self]
  have e := large_sieve hq (Y^8) (2*X+1) (stepPairs X d) sub avoid
  let M := mass (active Y d) (Y^8)
  have hm1 : 1 ≤ M := mass_unit hy hnd
  have cost : (((Y^8:ℕ):ℝ))^4 ≤ (X:ℝ) := by
    rw [← Nat.cast_pow,← pow_mul]
    exact_mod_cast h1
  have hxp : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have step : ((stepPairs X d).card:ℝ)*M ≤ 6*X := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < M)
    rw [mul_assoc,← sq]
    apply e.trans
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    change (2*(X:ℝ)+1)*M + _ ≤ 6*X*M
    nlinarith
  have nn : 0 ≤ loss d := prod_nonneg (fun _ _ => sq_nonneg _)
  have hu := pow_le_pow_left₀ (log_natCast_nonneg X) h3 2
  have h4 : log X ^ 2 ≤ 4096 * (32 * loss d * M) := by
    have m : log Y ^ 2 ≤ 32 * loss d * M := full_mass hy hnd
    linarith
  apply (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans
  linarith [mul_le_mul_of_nonneg_right step nn]

def block (X : ℕ) := medium (2*X) X
def LargeBlock (X : ℕ) : Prop :=
  2^32 ≤ X ∧ (X:ℝ) ≤ 8*(block X).card * log X

lemma eventually_large : ∀ᶠ X : ℕ in atTop, LargeBlock X := by
  filter_upwards [dyadic_primes,eventually_ge_atTop (2^32)] with X h hx
  have hX : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have lo : log (2*(X:ℝ)) ≤ 2*log X := by
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num) hX]
  refine ⟨hx,h.trans ?_⟩
  unfold block
  linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) (medium (2*X) X).card)]

def stepCap : ℝ := 786432 * 64

lemma scaled_step {X : ℕ} (h : LargeBlock X) {d : ℕ} (hd : 0 < d) :
    ((stepPairs X d).card:ℝ) * X ≤ stepCap * ((block X).card:ℝ)^2 * loss d := by
  have hp : 1 < X := by have := h.1; omega
  have lp : 0 < log X := log_pos (by exact_mod_cast hp)
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) h.2 2
  have hl : 0 ≤ loss d := prod_nonneg (fun _ _ => sq_nonneg _)
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ)*log X ^ 2)
  unfold stepCap
  linarith [mul_le_mul_of_nonneg_right (step_bound h.1 hd) (sq_nonneg (X:ℝ)),
    mul_le_mul_of_nonneg_right he (mul_nonneg hX.le hl)]

def pairsOf (H X : ℕ) := block H ×ˢ block X
def val (a : ℕ × ℕ) := a.1+a.2
def values (H X : ℕ) := (pairsOf H X).image val
def hits (H X n : ℕ) := (pairsOf H X).filter fun t => val t = n
def collisions (H X : ℕ) :=
  ((pairsOf H X) ×ˢ (pairsOf H X)).filter (fun t => val t.1 = val t.2)

lemma energy_cs (H X : ℕ) :
    ((pairsOf H X).card:ℝ)^2 ≤ (values H X).card * ((collisions H X).card:ℝ) := by
  have fst : (∑ n ∈ values H X, (hits H X n).card) = (pairsOf H X).card := by
    unfold hits
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    exact fun t h => mem_image_of_mem val h
  have snd : (∑ n ∈ values H X, (hits H X n).card ^ 2) = (collisions H X).card := by
    have eq (n : ℕ) : hits H X n ×ˢ hits H X n =
        (collisions H X).filter fun t => val t.1 = n := by
      ext t
      simp only [hits,collisions,mem_product,mem_filter]
      grind
    simp_rw [sq,← card_product,eq]
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    exact fun t h => mem_image_of_mem val (mem_product.mp (mem_filter.mp h).1).1
  have cs := sum_mul_sq_le_sq_mul_sq (values H X) (fun _ => (1:ℝ))
    (fun n => ((hits H X n).card:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  rw [← fst,← snd,Nat.cast_sum,Nat.cast_sum]
  push_cast
  exact cs

def rising (H X : ℕ) :=
  (range H).biUnion fun i =>
    (stepPairs H (i+1) ×ˢ stepPairs X (i+1)).image
      (fun u => ((u.1,u.2+(i+1)),(u.1+(i+1),u.2)))

lemma rising_mem {H X : ℕ} {s t : ℕ × ℕ} (hs : s ∈ pairsOf H X) (ht : t ∈ pairsOf H X)
    (e : val s = val t) (l : s.1 < t.1) : (s,t) ∈ rising H X := by
  obtain ⟨a,b⟩ := mem_product.mp hs
  obtain ⟨c,d⟩ := mem_product.mp ht
  have gt := (medium_rule a).2.1
  have le := (medium_rule c).2.2
  let i := t.1-s.1-1
  unfold val at e
  have e1 : s.1 + (i+1) = t.1 := by unfold i; omega
  have e2 : t.2 + (i+1) = s.2 := by unfold i; omega
  refine mem_biUnion.mpr ⟨i,mem_range.mpr (by unfold i; omega),?_⟩
  refine mem_image.mpr ⟨(s.1,t.2),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_filter.mpr ⟨a,by change s.1+(i+1) ∈ _; rwa [e1]⟩
  · exact mem_filter.mpr ⟨d,by change t.2+(i+1) ∈ _; rwa [e2]⟩
  simp [e1,e2]

lemma energy_le (H X : ℕ) :
    (collisions H X).card ≤ (pairsOf H X).card + 2 * (rising H X).card := by
  let T := (pairsOf H X).image (fun s => (s,s))
  let R := rising H X
  have sub : collisions H X ⊆ T ∪ (R ∪ R.image Prod.swap) := by
    rintro ⟨s,t⟩ h
    change (s,t) ∈ collisions H X at h
    have hs : s ∈ pairsOf H X := (mem_product.mp (mem_filter.mp h).1).1
    have ht : t ∈ pairsOf H X := (mem_product.mp (mem_filter.mp h).1).2
    have e : val s = val t := (mem_filter.mp h).2
    rcases lt_trichotomy s.1 t.1 with h|h|h
    · exact mem_union_right _ (mem_union_left _ (rising_mem hs ht e h))
    · have he : s = t := Prod.ext h (by unfold val at e; omega)
      subst t
      exact mem_union_left _ (mem_image_of_mem (fun s => (s,s)) hs)
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(t,s),rising_mem ht hs e.symm h,rfl⟩))
  apply (card_le_card sub).trans
  have t : T.card ≤ (pairsOf H X).card := card_image_le
  have s : (R.image Prod.swap).card ≤ R.card := card_image_le
  change _ ≤ _ + 2 * R.card
  have := card_union_le T (R ∪ R.image Prod.swap)
  have := card_union_le R (R.image Prod.swap)
  omega

lemma rising_count (H X : ℕ) :
    (rising H X).card ≤ ∑ i ∈ range H, (stepPairs H (i+1)).card * (stepPairs X (i+1)).card := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (card_product _ _).le

def overlapCap : ℝ := stepCap^2 * divisorCap

lemma overlap_nonneg : 0 ≤ overlapCap := mul_nonneg (sq_nonneg _) cap_pos.le

lemma rising_bound {H X : ℕ} (hh : LargeBlock H) (hx : LargeBlock X) :
    ((rising H X).card:ℝ) * X ≤ overlapCap * ((pairsOf H X).card:ℝ)^2 := by
  have hp : (0:ℝ) < H := by
    have := hh.1
    exact_mod_cast (show 0 < H by omega)
  apply le_of_mul_le_mul_right _ hp
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (rising_count H X)
  rw [Nat.cast_sum] at hc
  simp_rw [Nat.cast_mul] at hc
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg X)) hp.le).trans
  rw [sum_mul,sum_mul]
  let C := stepCap^2 * ((pairsOf H X).card:ℝ)^2
  apply le_trans (b:=∑ i ∈ range H, C * loss (i+1)^2)
  · apply sum_le_sum
    intro i _
    have a := scaled_step hh (Nat.succ_pos i)
    have b := scaled_step hx (Nat.succ_pos i)
    have e := mul_le_mul a b (by positivity) ((by positivity :
      (0:ℝ) ≤ ((stepPairs H (i+1)).card:ℝ)*H).trans a)
    unfold C pairsOf
    rw [card_product,Nat.cast_mul]
    exact le_trans (le_of_eq (by ring)) (e.trans (le_of_eq (by ring)))
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (loss_average H) (by unfold C; positivity)).trans
  unfold overlapCap C
  exact le_of_eq (by ring)

lemma large_rectangle {H X : ℕ} (hh : LargeBlock H) (hx : LargeBlock X)
    (hl : log H * log X ≤ H) :
    (X:ℝ) ≤ 64*(pairsOf H X).card := by
  have hp : (0:ℝ) < H := by
    have := hh.1
    exact_mod_cast (show 0 < H by omega)
  have e := mul_le_mul hh.2 hx.2 (Nat.cast_nonneg _) (hp.le.trans hh.2)
  apply le_of_mul_le_mul_right _ hp
  rw [pairsOf,card_product,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left hl (by positivity :
    (0:ℝ) ≤ 64*((block H).card:ℝ)*(block X).card)]

def yieldRate : ℝ := 1/(64 + 2*overlapCap)

lemma yield_pos : 0 < yieldRate := by
  have := overlap_nonneg
  unfold yieldRate
  positivity

lemma values_bound {H X : ℕ} (hh : LargeBlock H) (hx : LargeBlock X)
    (hl : log H * log X ≤ H) :
    yieldRate * X ≤ ((values H X).card:ℝ) := by
  have le := large_rectangle hh hx hl
  have n : 0 < X := by have := hx.1; omega
  have p : 0 < ((pairsOf H X).card:ℝ) := by
    have : (0:ℝ) < X := by exact_mod_cast n
    linarith
  have e := Nat.cast_le (α:=ℝ) |>.mpr (energy_le H X)
  push_cast at e
  have h : ((collisions H X).card:ℝ) * X ≤
      (64 + 2*overlapCap) * ((pairsOf H X).card:ℝ)^2 := by
    linarith [rising_bound hh hx,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg X),
      mul_le_mul_of_nonneg_left le p.le]
  have := overlap_nonneg
  rw [yieldRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((pairsOf H X).card:ℝ)^2)
  linarith [mul_le_mul_of_nonneg_right (energy_cs H X) (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (values H X).card)]

def sizeAt (X : ℕ) := ⌊4 * (log X * log (log X))⌋₊

lemma size_rule {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, LargeBlock (sizeAt X) ∧
      log (sizeAt X) * log X ≤ (sizeAt X:ℝ) ∧
      (sizeAt X:ℝ) ≤ 4*(log X * log (log X)) ∧ 2*(sizeAt X:ℝ) ≤ ε*X := by
  have l : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun X : ℕ => log (log X)) atTop atTop := tendsto_log_atTop.comp l
  have t : Tendsto sizeAt atTop atTop :=
    tendsto_nat_floor_atTop.comp ((l.atTop_mul_atTop₀ ll).const_mul_atTop (by norm_num : (0:ℝ)<4))
  filter_upwards [t.eventually eventually_large,l.eventually (eventually_ge_atTop 4),
    ll.eventually (eventually_ge_atTop 1),tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
        (show (0:ℝ)<√(ε/8) by positivity))] with X hh hl hll hlm
  have nn : 0 ≤ log X := log_natCast_nonneg X
  have v := mul_le_mul_of_nonneg_left (log_le_self nn) nn
  have h1 : 1 ≤ log X * log (log X) := one_le_mul_of_one_le_of_one_le (by linarith) hll
  have hb : (sizeAt X:ℝ) ≤ 4 * (log X * log (log X)) := Nat.floor_le (by linarith)
  refine ⟨hh,?_,hb,?_⟩
  · have s : 0 < sizeAt X := by have := hh.1; omega
    have u : (sizeAt X:ℝ) ≤ log X ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log X))]
    have k := log_le_log (by positivity : 0 < (sizeAt X:ℝ)) u
    rw [log_pow] at k
    push_cast at k
    have eq : 4*(log X * log (log X)) < (sizeAt X:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [mul_le_mul_of_nonneg_right k nn]
  rw [← sqrt_eq_rpow,Real.norm_of_nonneg nn,Real.norm_of_nonneg (sqrt_nonneg _)] at hlm
  have le := pow_le_pow_left₀ nn hlm 2
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)] at le
  linarith

def popular (X : ℕ) (c : ℝ) :=
  (values (sizeAt X) X) \ ((Ioc (2*X) (2*X+2*sizeAt X)) ∪
    (covered X (initial c X)).image Nat.succ)

def smallRate := yieldRate/48

lemma smallRate_pos : 0 < smallRate := div_pos yield_pos (by norm_num)

lemma popular_count : ∀ᶠ X : ℕ in atTop, yieldRate/2*X ≤ ((popular X smallRate).card:ℝ) := by
  have pos := yield_pos
  filter_upwards [eventually_large,size_rule (by positivity : 0 < yieldRate/4),
    count_large,initial_bound smallRate_pos] with X hx hh hq hb
  let E := Ioc (2*X) (2*X+2*sizeAt X)
  let B := initial smallRate X
  let T := (covered X B).image Nat.succ
  have valb := values_bound hh.1 hx hh.2.1
  have t : T.card ≤ B.card * (3*X).primesLE.card :=
    card_image_le.trans (card_image_le.trans (card_product _ _).le)
  have t' := Nat.cast_le (α:=ℝ) |>.mpr t
  rw [Nat.cast_mul] at t'
  have tB : (T.card:ℝ) ≤ yieldRate/4*X := by
    have m := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (3*X).primesLE.card)
    change (T.card:ℝ) ≤ ((initial smallRate X).card:ℝ)*_ at t'
    rw [smallRate] at m t'
    linarith [mul_le_mul_of_nonneg_left hq pos.le]
  have e : (E.card:ℝ) ≤ yieldRate/4*X := by
    rw [show E.card = 2*sizeAt X by unfold E; rw [Nat.card_Ioc]; omega,Nat.cast_mul,Nat.cast_ofNat]
    exact hh.2.2.2
  have w : (values (sizeAt X) X).card ≤ (popular X smallRate).card + (E.card+T.card) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_union_le E T) _)
  have w' := Nat.cast_le (α:=ℝ) |>.mpr w
  rw [Nat.cast_add,Nat.cast_add] at w'
  linarith

def Minimum (n p : ℕ) : Prop :=
  p.Prime ∧ p ≤ n ∧ (n-p).Prime ∧ ∀ r : ℕ, r.Prime → (n-r).Prime → p ≤ r

lemma least_of_hit {p n : ℕ} (h : p.Prime) (h' : (n-p).Prime) :
    ∃ q ≤ p, Minimum n q := by
  have ex : ∃ r : ℕ, r.Prime ∧ (n-r).Prime := ⟨p,h,h'⟩
  obtain ⟨u,v⟩ := Nat.find_spec ex
  have := v.two_le
  exact ⟨Nat.find ex,Nat.find_min' ex ⟨h,h'⟩,u,by omega,v,
    fun r a b => Nat.find_min' ex ⟨a,b⟩⟩

lemma popular_prop {X n : ℕ} (hx : 8 ≤ X) (hl : 2 ≤ log X)
    (hh : LargeBlock (sizeAt X)) (hu : (sizeAt X:ℝ) ≤ 4*(log X * log (log X)))
    (hn : n ∈ popular X smallRate) :
    X < n ∧ n ≤ 2*X ∧ Even n ∧ ∃ q : ℕ, Minimum n q ∧
      smallRate/4 * log n * log (log n) < (q:ℝ) ∧ (q:ℝ) ≤ 8 * log n * log (log n) := by
  obtain ⟨hw,he⟩ := mem_sdiff.mp hn
  obtain ⟨⟨p,r⟩,ht,eq⟩ := mem_image.mp hw
  change p+r = n at eq
  obtain ⟨a,b⟩ := mem_product.mp ht
  obtain ⟨pr,lp,up⟩ := medium_rule a
  obtain ⟨qr,lr,ur⟩ := medium_rule b
  change sizeAt X < p at lp
  change p ≤ 2*sizeAt X at up
  change X < r at lr
  change r ≤ 2*X at ur
  have hp := hh.1
  have gt : X < n := by omega
  have le : n ≤ 2*X := by
    by_contra! l
    exact he (mem_union_left _ (mem_Ioc.mpr ⟨l,by omega⟩))
  have even : Even n := by
    rw [← eq]
    exact (pr.odd_of_ne_two (by omega)).add_odd (qr.odd_of_ne_two (by omega))
  obtain ⟨q,hq,hm⟩ := least_of_hit (n:=n) pr (by rwa [← eq,Nat.add_sub_cancel_left])
  refine ⟨gt,le,even,q,hm,?_,?_⟩
  · by_contra! e
    have ch := log_compare (by omega) hl gt (by omega)
    have low : (q:ℝ) ≤ log X * (smallRate * log (log X)) := by
      linarith [mul_le_mul_of_nonneg_left ch smallRate_pos.le]
    have iq : q ∈ initial smallRate X := Nat.mem_primesLE.mpr ⟨Nat.le_floor low,hm.1⟩
    have ir : n-q ∈ (3*X).primesLE := Nat.mem_primesLE.mpr ⟨by omega,hm.2.2.1⟩
    have hqn := hm.2.1
    apply he
    apply mem_union_right
    refine mem_image.mpr ⟨n-1,?_,by omega⟩
    exact mem_image.mpr ⟨(q,n-q),mem_product.mpr ⟨iq,ir⟩,by dsimp; omega⟩
  have l1 : log X ≤ log n := log_le_log (by positivity) (by exact_mod_cast gt.le)
  have l2 := log_le_log (by linarith : 0 < log X) l1
  have t : (q:ℝ) ≤ 2*(sizeAt X:ℝ) := by exact_mod_cast hq.trans up
  linarith [mul_le_mul l1 l2 (log_nonneg (by linarith)) (by linarith)]

theorem dyadic_minimum :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      δ*X ≤ (S.card:ℝ) ∧ ∀ n ∈ S, X < n ∧ n ≤ 2*X ∧ Even n ∧
        ∃ p : ℕ, Minimum n p ∧ c * log n * log (log n) < (p:ℝ) ∧
          (p:ℝ) ≤ 8 * log n * log (log n) := by
  have l : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨yieldRate/2,smallRate/4,div_pos yield_pos (by norm_num),
    div_pos smallRate_pos (by norm_num),?_⟩
  filter_upwards [popular_count,size_rule (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 8,l.eventually (eventually_ge_atTop 2)] with X hc hh hx hl
  exact ⟨popular X smallRate,hc,fun _ hn => popular_prop hx hl hh.1 hh.2.2.1 hn⟩

end PrimePairSieve
end
#print axioms PrimePairSieve.step_bound
#print axioms PrimePairSieve.energy_cs
#print axioms PrimePairSieve.values_bound
#print axioms PrimePairSieve.popular_count
#print axioms PrimePairSieve.dyadic_minimum
