import KCount

namespace Kimberling
open scoped Classical
noncomputable section

private abbrev Tape := ℕ → ℕ × ℕ × ℕ

private def seen (u : Tape) (n : ℕ) :=
  Used (fun i => (u i).1) (fun i => (u i).2.1) (fun i => (u i).2.2) n

private theorem seen_bounded (u : Tape) (n : ℕ) :
    ∃ M, ∀ k, seen u n k → k ≤ M := by
  induction n with
  | zero =>
    refine ⟨(u 0).1 + (u 0).2.1 + (u 0).2.2,?_⟩
    rintro k ⟨i,h,e⟩
    have : i = 0 := by omega
    subst i
    dsimp only at e
    omega
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨M + (u (n+1)).1 + (u (n+1)).2.1 + (u (n+1)).2.2,?_⟩
    rintro k ⟨i,h,e⟩
    by_cases he : i = n+1
    · subst i; dsimp only at e; omega
    have := hM k ⟨i,by omega,e⟩
    omega

private theorem next_exists (u : Tape) (n : ℕ) :
    ∃ w : ℕ × ℕ × ℕ,
      IsLeast {k | 2 * (u n).2.1 ≤ k ∧ ¬ seen u n k} w.1 ∧
      IsLeast {k | 1 ≤ k ∧ ¬ seen u n k ∧ k ≠ w.1} w.2.1 ∧
      w.2.2 = w.1 + w.2.1 := by
  obtain ⟨M,hM⟩ := seen_bounded u n
  have ha : ∃ k, 2 * (u n).2.1 ≤ k ∧ ¬ seen u n k := by
    refine ⟨2 * (u n).2.1 + M + 1, by omega, fun h => ?_⟩
    have := hM _ h
    omega
  let a := Nat.find ha
  have hb : ∃ k, 1 ≤ k ∧ ¬ seen u n k ∧ k ≠ a := by
    refine ⟨a + M + 1,by omega,fun h => ?_,by omega⟩
    have := hM _ h
    omega
  exact ⟨(a,Nat.find hb,a+Nat.find hb),⟨Nat.find_spec ha,fun _ h => Nat.find_min' ha h⟩,
    ⟨Nat.find_spec hb,fun _ h => Nat.find_min' hb h⟩,rfl⟩

private def stage : ℕ → Tape :=
  Nat.rec (fun _ => (1,2,3)) (fun n u i =>
    if i = n+1 then (next_exists u n).choose else u i)

private theorem stable {i n : ℕ} (hi : i ≤ n) :
    stage n i = stage i i := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    change (if i = n+1 then (next_exists (stage n) n).choose else stage n i) = _
    rw [ite_eq_right (by omega),ih]

private def limitTape (i : ℕ) := stage i i

private theorem seen_limit (n : ℕ) : seen (stage n) n = seen limitTape n := by
  funext k
  apply propext
  constructor <;> rintro ⟨i,hi,e⟩ <;> refine ⟨i,hi,?_⟩
  · simpa only [stable hi,limitTape] using e
  · simpa only [stable hi,limitTape] using e

private theorem step_eq (n : ℕ) : limitTape (n+1) = (next_exists (stage n) n).choose := by
  change (if n+1 = n+1 then (next_exists (stage n) n).choose else stage n (n+1)) = _
  exact ite_eq_left rfl

def canonical : System where
  a i := (limitTape i).1
  b i := (limitTape i).2.1
  c i := (limitTape i).2.2
  a0 := rfl
  b0 := rfl
  c0 := rfl
  pickA n := by
    change IsLeast {k | 2 * (stage n n).2.1 ≤ k ∧ ¬ seen limitTape n k} (limitTape (n+1)).1
    rw [← seen_limit,step_eq]
    exact (next_exists (stage n) n).choose_spec.1
  pickB n := by
    change IsLeast {k | 1 ≤ k ∧ ¬ seen limitTape n k ∧ k ≠ (limitTape (n+1)).1}
      (limitTape (n+1)).2.1
    rw [← seen_limit,step_eq]
    exact (next_exists (stage n) n).choose_spec.2.1
  add n := by
    rw [step_eq]
    exact (next_exists (stage n) n).choose_spec.2.2

theorem unique_at (S T : System) (n : ℕ) :
    S.a n = T.a n ∧ S.b n = T.b n ∧ S.c n = T.c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [S.a0,S.b0,S.c0,T.a0,T.b0,T.c0]
    | succ n =>
      have used : Used S.a S.b S.c n = Used T.a T.b T.c n := by
        funext k
        apply propext
        constructor <;> rintro ⟨i,hi,e⟩ <;> refine ⟨i,hi,?_⟩
        · obtain ⟨a,b,c⟩ := ih i (by omega)
          rwa [a,b,c] at e
        · obtain ⟨a,b,c⟩ := ih i (by omega)
          rwa [a,b,c]
      have ha := S.pickA n
      rw [(ih n (by omega)).2.1,used] at ha
      have ea := ha.unique (T.pickA n)
      have hb := S.pickB n
      rw [ea,used] at hb
      have eb := hb.unique (T.pickB n)
      exact ⟨ea,eb,by rw [cEq,cEq,ea,eb]⟩

theorem system_unique (S T : System) : S = T := by
  have ea : S.a = T.a := funext fun i => (unique_at S T i).1
  have eb : S.b = T.b := funext fun i => (unique_at S T i).2.1
  have ec : S.c = T.c := funext fun i => (unique_at S T i).2.2
  cases S; cases T
  simp_all

#print axioms Kimberling.canonical
#print axioms Kimberling.system_unique

end
end Kimberling
