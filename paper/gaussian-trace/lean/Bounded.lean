import Quadratic

/-! Balanced representatives for a fixed value of Q.
The descent is independent of all statements on primes. -/
namespace GaussianTrace
open GaussianInt

def Balanced (z u v : G) :=
  (u = 0 ∧ v.norm ≤ 2*z.norm) ∨
  (u ≠ 0 ∧ 2*z.norm ≤ u.norm ∧ u.norm ≤ v.norm ∧
    u.norm * v.norm ≤ 4*(Q z u v).norm)

private lemma rounded (z u : G) : ∃ k : G, 2*(z-k*u).norm ≤ u.norm ∨ u = 0 := by
  by_cases hu : u = 0
  · exact ⟨0,Or.inr hu⟩
  let p := fun n : ℤ => ∃ k : G, (z-k*u).norm = n
  have hb : BddBelow {n | p n} := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact GaussianInt.norm_nonneg _
  obtain ⟨n,⟨k,hk⟩,hm⟩ := Int.exists_least_of_bdd hb (show ∃ n, p n from ⟨_,0,rfl⟩)
  let w : G := z-k*u
  have hs (t : G) : w.norm ≤ (w-t*u).norm := by
    change (z-k*u).norm ≤ _
    rw [hk]
    exact hm _ ⟨k+t,by rw [show z-(k+t)*u=w-t*u by unfold w;ring]⟩
  let a := w.re*u.re+w.im*u.im
  let b := w.im*u.re-w.re*u.im
  let i : G := ⟨0,1⟩
  have he : ∀ t : G, (w-t*u).norm =
      w.norm+t.norm*u.norm-2*(t.re*a+t.im*b) := by
    intro t
    simp only [Zsqrtd.norm_def,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul,a,b]
    ring
  have h (t : G) (ht : t.norm = 1) : 2*(t.re*a+t.im*b) ≤ u.norm := by
    have h' := hs t
    rw [he,ht,one_mul] at h'
    omega
  have h₁ := h 1 (by decide)
  have h₂ := h (-1) (by decide)
  have h₃ := h i (by decide)
  have h₄ := h (-i) (by decide)
  change 2*(1*a+0*b) ≤ u.norm at h₁
  change 2*(-1*a+0*b) ≤ u.norm at h₂
  change 2*(0*a+1*b) ≤ u.norm at h₃
  change 2*(0*a+ -1*b) ≤ u.norm at h₄
  have ja : 4*a^2 ≤ u.norm^2 := by
    nlinarith [mul_nonneg (show 0 ≤ u.norm+2*a by omega) (show 0 ≤ u.norm-2*a by omega)]
  have jb : 4*b^2 ≤ u.norm^2 := by
    nlinarith [mul_nonneg (show 0 ≤ u.norm+2*b by omega) (show 0 ≤ u.norm-2*b by omega)]
  have hc : a^2+b^2 = w.norm*u.norm := by
    unfold a b
    simp only [Zsqrtd.norm_def]
    ring
  refine ⟨k,Or.inl ?_⟩
  change 2*w.norm ≤ _
  apply le_of_mul_le_mul_right _ (GaussianInt.norm_pos.mpr hu)
  nlinarith

lemma norm_est (a b : G) : (a-b).norm ≤ 2*a.norm+2*b.norm := by
  have h := GaussianInt.norm_nonneg (a+b)
  simp only [Zsqrtd.norm_def,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_add,Zsqrtd.im_add] at *
  linarith

lemma product_bound {z u v : G} (hz : 2*z.norm ≤ u.norm) (hu : u.norm ≤ v.norm) :
    u.norm * v.norm ≤ 4*(Q z u v).norm := by
  have h := norm_est (Q z u v) (z*z)
  rw [show Q z u v-z*z=u*v by unfold Q;ring,Zsqrtd.norm_mul,Zsqrtd.norm_mul] at h
  have ha : 4*z.norm*z.norm ≤ u.norm*v.norm := by
    rw [show 4*z.norm*z.norm = (2*z.norm)*(2*z.norm) by ring]
    exact mul_le_mul hz (hz.trans hu) (by linarith [GaussianInt.norm_nonneg z])
      (GaussianInt.norm_nonneg u)
  linarith

def Representative (z u v : G) : Prop :=
  ∃ x a b : G, Q x a b = Q z u v ∧ Balanced x a b ∧
    (Exceptional z u v → Exceptional x a b) ∧ (Split x a b → Split z u v)

lemma shear_q (z u v k : G) : Q (z-k*u) u (shear z u v k) = Q z u v := by
  unfold Q shear
  ring

private lemma rep_shear {z u v k : G}
    (h : Representative (z-k*u) u (shear z u v k)) : Representative z u v := by
  obtain ⟨x,a,b,hq,hr,he,hs⟩ := h
  refine ⟨x,a,b,hq.trans (shear_q _ _ _ _),hr,fun ht => he ?_,fun s => lift_shear (hs s)⟩
  refine ⟨by rw [map_sub,map_mul,ht.1,ht.2.1,mul_zero,sub_zero],ht.2.1,?_⟩
  unfold shear
  simp only [map_add,map_sub,map_mul,show red 2 = 0 by decide,ht.2.1,ht.2.2]
  ring

private lemma rep_swap {z u v : G} (h : Representative z v u) : Representative z u v := by
  obtain ⟨x,a,b,hq,hr,he,hs⟩ := h
  refine ⟨x,a,b,hq.trans (by unfold Q;rw [mul_comm v]),hr,?_,fun s => transpose (hs s)⟩
  exact fun ht => he ⟨ht.1,ht.2.2,ht.2.1⟩

private lemma rep_zero {z v : G} (hz : Q z 0 v ≠ 0) : Representative z 0 v := by
  have hn : 2*z ≠ 0 := by
    apply mul_ne_zero (by decide : (2:G) ≠ 0)
    intro he
    exact hz (by simp [he,Q])
  obtain ⟨k,hk⟩ := rounded v (2*z)
  have hh := hk.resolve_right hn
  rw [Zsqrtd.norm_mul,show (2:G).norm = 4 by decide] at hh
  apply rep_shear (k := -k)
  have he : shear z 0 v (-k) = v-k*(2*z) := by unfold shear;ring
  rw [mul_zero,sub_zero,he]
  exact ⟨_,_,_,rfl,Or.inl ⟨rfl,by linarith⟩,id,id⟩

theorem reduce_target (z u v : G) (hd : Q z u v ≠ 0) : Representative z u v := by
  by_cases hu : u = 0
  · subst u
    exact rep_zero hd
  obtain ⟨k,hk⟩ := rounded z u
  have h := hk.resolve_right hu
  apply rep_shear (k:=k)
  rcases le_or_gt u.norm (shear z u v k).norm with he|he
  · exact ⟨_,_,_,rfl,Or.inr ⟨hu,h,he,product_bound h he⟩,id,id⟩
  apply rep_swap
  apply reduce_target
  rw [show Q (z-k*u) (shear z u v k) u = Q z u v by
    unfold Q shear;ring]
  exact hd
termination_by u.norm.natAbs
decreasing_by
  have := GaussianInt.norm_nonneg (shear z u v k)
  omega

theorem bounded_iff (B : ℤ) :
    (∀ z u v : G, Exceptional z u v → (Q z u v).norm ≤ B → Split z u v) ↔
    (∀ z u v : G, Exceptional z u v → (Q z u v).norm ≤ B → Balanced z u v → Split z u v) := by
  refine ⟨fun h z u v he hd _ => h z u v he hd,?_⟩
  intro h z u v he hd
  have hn : Q z u v ≠ 0 := by
    intro hh
    have h' := congrArg red hh
    rw [Q,map_add,red_sq,map_mul,he.1,he.2.1,zero_mul,add_zero,map_zero] at h'
    exact one_ne_zero h'
  obtain ⟨x,a,b,hq,hr,hx,hs⟩ := reduce_target _ _ _ hn
  exact hs (h _ _ _ (hx he) (by rwa [hq]) hr)


def rot (x : G) : G := (⟨0,1⟩:G)*x
def invrot (x : G) : G := (⟨0,-1⟩:G)*x
def Quadrant (x : G) := 0 < x.re ∧ 0 ≤ x.im

private lemma rot_principle (P : G → Prop) (hr : ∀ x, P (rot x) → P x)
    (h : ∀ x, Quadrant x → P x) (x : G) (hx : x ≠ 0) : P x := by
  have hn : x.re ≠ 0 ∨ x.im ≠ 0 := by
    by_contra! ht
    exact hx (Zsqrtd.ext ht.1 ht.2)
  have H (w : G) : (rot w).re = -w.im ∧ (rot w).im = w.re := by
    simp [rot,Zsqrtd.re_mul,Zsqrtd.im_mul]
  have hc : Quadrant x ∨ Quadrant (rot x) ∨ Quadrant (rot (rot x)) ∨
      Quadrant (rot (rot (rot x))) := by
    have := H x
    have := H (rot x)
    have := H (rot (rot x))
    unfold Quadrant
    omega
  rcases hc with ha|ha|ha|ha
  · exact h _ ha
  · exact hr _ (h _ ha)
  · exact hr _ (hr _ (h _ ha))
  exact hr _ (hr _ (hr _ (h _ ha)))

private lemma rot_norm (x : G) : (rot x).norm = x.norm := by
  rw [rot,Zsqrtd.norm_mul,show (⟨0,1⟩ : G).norm = 1 by decide,one_mul]

private lemma invrot_norm (x : G) : (invrot x).norm = x.norm := by
  rw [invrot,Zsqrtd.norm_mul,show (⟨0,-1⟩ : G).norm = 1 by decide,one_mul]

private lemma rot_zero {x : G} : rot x = 0 ↔ x = 0 :=
  by rw [rot,mul_eq_zero,or_iff_right (by decide : (⟨0,1⟩:G) ≠ 0)]

private lemma rot_all (z u v : G) : Q (rot z) (rot u) (rot v) = -Q z u v := by
  unfold Q rot
  rw [mul_pow,mul_mul_mul_comm (⟨0,1⟩:G) u (⟨0,1⟩:G) v,← sq,
      show (⟨0,1⟩:G)^2 = -1 by decide]
  ring

private lemma rot_off (z u v : G) : Q z (rot u) (invrot v) = Q z u v := by
  unfold Q rot invrot
  rw [mul_mul_mul_comm (⟨0,1⟩:G) u (⟨0,-1⟩:G) v,
    show (⟨0,1⟩:G)*(⟨0,-1⟩:G)=1 by decide, one_mul]

private lemma undo_all {z u v : G} (h : Split (rot z) (rot u) (rot v)) : Split z u v := by
  obtain ⟨x,a,b,hx,hy⟩ := h
  apply flip
  have hm (t : G) : rot (rot t) = -t := by
    unfold rot
    rw [← mul_assoc,show (⟨0,1⟩:G)*(⟨0,1⟩:G)= -1 by decide,neg_one_mul]
  have hp : Prime (Q (rot x) (rot a) (rot b)) := by rwa [rot_all,prime_neg]
  have hh : Prime (Q (rot (rot z-x)) (rot (rot u-a)) (rot (rot v-b))) := by
    rwa [rot_all,prime_neg]
  have hd (s t : G) : rot (rot s-t) = -s-rot t := by
    change (⟨0,1⟩:G)*(rot s-t) = _
    rw [mul_sub,show (⟨0,1⟩:G)*rot s = -s from hm s]
    rfl
  simp only [hd] at hh
  refine ⟨-rot x,rot a,rot b,by simpa [Q] using hp,?_⟩
  convert hh using 1
  unfold Q
  ring

private lemma undo_off {z u v : G} (h : Split z (rot u) (invrot v)) : Split z u v := by
  obtain ⟨x,a,b,hx,hy⟩ := h
  have hm (s t : G) : rot (invrot s-t) = s-rot t := by
    unfold rot invrot
    rw [mul_sub,← mul_assoc,show (⟨0,1⟩:G)*(⟨0,-1⟩:G)=1 by decide,one_mul]
  have hn (s t : G) : invrot (rot s-t) = s-invrot t := by
    unfold rot invrot
    rw [mul_sub,← mul_assoc,show (⟨0,-1⟩:G)*(⟨0,1⟩:G)=1 by decide,one_mul]
  refine ⟨x,invrot a,rot b,?_,?_⟩
  · rw [Q,mul_comm (invrot a),← Q,rot_off,Q,mul_comm b]
    exact hx
  rw [Q,mul_comm (u-invrot a),← Q,← hm,← hn,rot_off,Q,mul_comm (invrot v-b)]
  exact hy

def Region (B : ℤ) (z u v : G) :=
  Exceptional z u v ∧ (Q z u v).norm ≤ B ∧ Balanced z u v

private lemma region_all {B : ℤ} {z u v : G} (h : Region B z u v) :
    Region B (rot z) (rot u) (rot v) := by
  have hh (t : G) : red (rot t) = red t := by
    rw [rot,map_mul,show red (⟨0,1⟩:G) = 1 by decide,one_mul]
  simp only [Region,Exceptional,hh,Balanced,rot_zero,ne_eq,rot_norm,rot_all,Zsqrtd.norm_neg]
  exact h

private lemma region_off {B : ℤ} {z u v : G} (h : Region B z u v) :
    Region B z (rot u) (invrot v) := by
  have hh (t : G) : red (rot t) = red t := by
    rw [rot,map_mul,show red (⟨0,1⟩:G) = 1 by decide,one_mul]
  have hi (t : G) : red (invrot t) = red t := by
    rw [invrot,map_mul,show red (⟨0,-1⟩:G) = 1 by decide,one_mul]
  simp only [Region,Exceptional,hh,hi,Balanced,rot_zero,ne_eq,rot_norm,invrot_norm,rot_off]
  exact h

theorem normalized_iff (B : ℤ) :
    (∀ z u v : G, Exceptional z u v → (Q z u v).norm ≤ B → Split z u v) ↔
    (∀ z u v : G, Region B z u v → Quadrant z → u = 0 ∨ Quadrant u → Split z u v) := by
  rw [bounded_iff]
  refine ⟨fun h z u v hr _ _ => h _ _ _ hr.1 hr.2.1 hr.2.2,?_⟩
  intro h z u v he hd hr
  have h₁ (x : G) (hx : Quadrant x) (a b : G) (hh : Region B x a b) : Split x a b := by
    by_cases ha : a = 0
    · exact h _ _ _ hh hx (Or.inl ha)
    exact rot_principle (fun y => ∀ w, Region B x y w → Split x y w)
      (fun _ hi _ hv => undo_off (hi _ (region_off hv)))
      (fun _ hy _ hv => h _ _ _ hv hx (Or.inr hy)) a ha b hh
  have hn : z ≠ 0 := by
    intro hz
    have hz' := he.1
    rw [hz,map_zero] at hz'
    exact zero_ne_one hz'
  exact rot_principle (fun x => ∀ a b, Region B x a b → Split x a b)
    (fun _ hi _ _ hv => undo_all (hi _ _ (region_all hv))) h₁ z hn u v ⟨he,hd,hr⟩

theorem region_bounds {R : ℤ} (hR : 0 ≤ R) {z u v : G} (h : Region (R^2) z u v) :
    z.norm ≤ R ∧ u.norm ≤ 2*R ∧
    ((u = 0 ∧ v.norm ≤ 2*z.norm) ∨
      (u ≠ 0 ∧ 2*z.norm ≤ u.norm ∧ u.norm ≤ v.norm ∧ u.norm*v.norm ≤ 4*R^2)) := by
  obtain ⟨_,hn,hh⟩ := h
  rcases hh with ⟨hu,hv⟩|⟨hu,hz,hv,hp⟩
  · rw [hu,Q,zero_mul,add_zero,sq,Zsqrtd.norm_mul] at hn
    exact ⟨by nlinarith,by rw [hu,Zsqrtd.norm_zero];omega,Or.inl ⟨hu,hv⟩⟩
  have h' := GaussianInt.norm_nonneg u
  have hh : u.norm ≤ 2*R := by nlinarith [mul_le_mul_of_nonneg_left hv h']
  exact ⟨by omega,hh,Or.inr ⟨hu,hz,hv,by linarith⟩⟩

end GaussianTrace
