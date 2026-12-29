import MovingDigits
namespace Sliding
open Finset

def EqCircle (x y : ℝ) : Prop := ∃ z : ℤ, x = y-z

theorem transport (d g : ℕ → ℤ) (u : ℕ → ℝ) (n : ℕ) (h0 : d 0 = 1)
    (hd : ∀ i < n, d (i+1) = d i * g i)
    (hu : ∀ i < n, EqCircle (g i * u (i+1)) (u i)) :
    EqCircle (d n * u n) (u 0) := by
  induction n with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (fun i hi => hd i (by omega)) (fun i hi => hu i (by omega))
    obtain ⟨w,hw⟩ := hu n (by omega)
    refine ⟨z+d n*w, ?_⟩
    rw [hd n (by omega),Int.cast_mul,mul_assoc,hw,mul_sub,hz]
    push_cast
    ring

theorem liftPhase {d p : ℤ} {u v u' v' x : ℝ}
    (hu : EqCircle (d*u') u) (hv : EqCircle (d*v') v)
    (hx : EqCircle x (u'*p+v')) : EqCircle (d*x) (u*p+v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  obtain ⟨c,hc⟩ := hx
  refine ⟨a*p+b+d*c,?_⟩
  rw [hc,mul_sub,mul_add,←mul_assoc,ha,hb]
  push_cast
  ring

theorem combine (I : Finset ℕ) (w : ℕ → ℝ) (p e : ℕ → ℤ) (u v : ℝ)
    (h : ∀ i, EqCircle (w i) (u*p i+v)) :
    EqCircle (∑ i ∈ I, (e i : ℝ)*w i)
      (u*↑(∑ i ∈ I, e i*p i) + v*↑(∑ i ∈ I, e i)) := by
  unfold EqCircle at *
  choose z hz using h
  refine ⟨∑ i ∈ I, e i*z i,?_⟩
  push_cast
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [hz i]
  ring

theorem smallLift {s t : ℤ} {u v x δ : ℝ} (ha : Avoid u v s t δ)
    (hx : EqCircle x (u*t+v*s)) (hl : 0 < |x|) (hh : |x| < δ) (hd : δ < 1) :
    False := by
  obtain ⟨z,hz⟩ := hx
  rcases ha with ⟨rfl,rfl⟩ | ha
  · simp at hz
    have hne : z ≠ 0 := by
      intro he
      simp [hz,he] at hl
    have hone : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hz,abs_neg] at hh
    linarith
  rw [hz] at hh
  exact (ha z).not_ge hh.le

/-- No nonempty signed word ending in the last row can vanish in either column.
Here t is the row total, p the first entry, and w the lifted moving digit. -/
theorem decode (n : ℕ) (w : ℕ → ℝ) (p t e : ℕ → ℤ) (u v δ : ℝ)
    (h : 0 < w 0) (hs : ∀ i < n, 2*w i < w (i+1))
    (he : ∀ i ≤ n, |e i| ≤ 1) (hn : e n ≠ 0)
    (hb : 2*w n ≤ δ) (hd : δ < 1)
    (hw : ∀ i, EqCircle (w i) (u*p i+v))
    (hp : Avoid u v (∑ i ∈ range (n+1), e i) 0 δ)
    (hq : Avoid u v (∑ i ∈ range (n+1), e i) (∑ i ∈ range (n+1), e i*t i) δ) :
    (∑ i ∈ range (n+1), e i*p i) ≠ 0 ∧
    (∑ i ∈ range (n+1), e i*(t i-p i)) ≠ 0 := by
  obtain ⟨hl,hr⟩ := terminal w e n h hs he hn
  have hx := combine (range (n+1)) w p e u v hw
  constructor
  · intro hzero
    rw [hzero] at hx
    exact smallLift hp hx hl (hr.trans_le hb) hd
  intro hzero
  simp only [mul_sub, sum_sub_distrib, sub_eq_zero] at hzero
  rw [hzero] at hq
  exact smallLift hq hx hl (hr.trans_le hb) hd

end Sliding
#print axioms Sliding.transport
#print axioms Sliding.liftPhase
#print axioms Sliding.combine
#print axioms Sliding.smallLift
#print axioms Sliding.decode
