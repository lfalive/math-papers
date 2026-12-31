import ColourFee
import ColourThreshold
import Mathlib.Data.List.Sort

namespace FiveColours
open Sieve

abbrev Plan := List (ℕ × ℕ)
def unpack : ℕ → ℕ → Plan
  | 0, _ => []
  | d+1, v => codes[v%10]! :: unpack d (v/10)

def targets (P : Plan) := P.map fun x ↦ (x.1+x.2)%5

def valid (k : ℕ) (bonus : Bool) : List ℕ → Plan → Bool
 | _, [] => true
 | U, (i,j)::P =>
   codes.contains (i,j) && cost i j ((i+j)%5) (targets P) U < gain k i j (bonus && P.isEmpty) &&
     valid k bonus (i::j::U) P

def certificate (k : ℕ) (P : Plan) :=
  valid k false [] P || (targets P == List.replicate 9 3 && valid k true [] P)

def EndOk (bonus : Bool) (F : List ℕ) : Prop :=
  bonus = true → ∀ n, F.getLast? = some n → n ∉ misses

def profiles : ℕ → ℕ → List (List ℕ)
 | 0, _ => [[]]
 | d+1, r => ((List.range 5).filter (fun n ↦ r ≤ n)).flatMap fun m ↦
     (profiles d m).map (m :: ·)

def sorted (T : List ℕ) := T.insertionSort (· ≤ ·)

lemma profile_mem {T : List ℕ} {r : ℕ} (hT : T.Pairwise (· ≤ ·))
    (hR : ∀ t ∈ T, r ≤ t ∧ t<5) : T ∈ profiles T.length r := by
  induction T generalizing r with
  | nil => simp [profiles]
  | cons a T ih =>
    rw [List.pairwise_cons] at hT
    have ha := hR a List.mem_cons_self
    rw [List.length_cons,profiles]
    exact List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr ha.2,
      decide_eq_true ha.1⟩,List.mem_map.mpr ⟨T,ih hT.2 (fun t ht =>
      ⟨hT.1 t ht,(hR t (List.mem_cons_of_mem _ ht)).2⟩),rfl⟩⟩

lemma profile_of {F : List ℕ} : sorted (colors F) ∈ profiles F.length 0 := by
  have h := List.perm_insertionSort (· ≤ ·) (colors F)
  have hh : (sorted (colors F)).length = F.length := by simp [colors,sorted]
  rw [← hh]
  refine profile_mem (List.pairwise_insertionSort _ _) ?_
  intro t ht
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (h.mem_iff.mp ht)
  omega

lemma lift_permutation {T F : List ℕ} (h : T.Perm (colors F)) :
    ∃ G : List ℕ, G.Perm F ∧ colors G=T := by
  induction T generalizing F with
  | nil =>
    have hh := h.length_eq
    simp [colors] at hh
    exact ⟨F,.refl _,by simp [colors,List.length_eq_zero_iff.mp hh.symm]⟩
  | cons t T ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.mem_iff.mp List.mem_cons_self)
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
    have hm : (x::(a++b)).Perm (a++x::b) := List.perm_middle.symm
    have hc : T.Perm (colors (a++b)) :=
      (h.trans ((hm.map (fun u ↦ u%5)).symm)).cons_inv
    obtain ⟨G,hG,hT⟩ := ih hc
    exact ⟨x::G,(List.Perm.cons x hG).trans hm,by rw [← hT]; rfl⟩


lemma place_last {F : List ℕ} (h : F.Nodup) (he : colors F = List.replicate 9 3) :
    ∃ G : List ℕ, G.Perm F ∧ colors G=colors F ∧ EndOk true G := by
  have hl : F.length = 9 := by simpa [colors] using congrArg List.length he
  have hs : misses.card < F.toFinset.card := by
    rw [List.toFinset_card_of_nodup h,hl]
    decide
  obtain ⟨n,hn,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hn)
  have hg : ((a++b)++[n]).Perm (a++n::b) := by
    have hh : (n::(a++b)).Perm (a++n::b) := List.perm_middle.symm
    exact List.perm_append_comm.trans (by simpa using hh)
  refine ⟨_,hg,?_,?_⟩
  · have hc : (colors ((a++b)++[n])).Perm (colors (a++n::b)) := hg.map _
    rw [he] at hc ⊢
    exact List.perm_replicate.mp hc
  intro _ x hx
  rw [List.getLast?_concat,Option.some.injEq] at hx
  exact hx ▸ hm

def Complete (k : ℕ) : Prop :=
  ∀ F : List ℕ, F.length = size k → F.Nodup →
  ∃ G : List ℕ, G.Perm F ∧ ∃ P bonus, colors G = targets P ∧ valid k bonus [] P ∧ EndOk bonus G

theorem from_table {k : ℕ} (D : List Plan)
    (hcover : D.map (fun P ↦ sorted (targets P)) = profiles (size k) 0)
    (hvalid : D.all (certificate k) = true) : Complete k := by
  intro F hF hnd
  have h := profile_of (F:=F)
  rw [hF,← hcover] at h
  obtain ⟨P,hP,he⟩ := List.mem_map.mp h
  have h₁ : (sorted (targets P)).Perm (targets P) := List.perm_insertionSort _ _
  have h₂ : (sorted (colors F)).Perm (colors F) := List.perm_insertionSort _ _
  rw [he] at h₁
  obtain ⟨G,hG,hc⟩ := lift_permutation (h₁.symm.trans h₂)
  have hv := List.all_eq_true.mp hvalid P hP
  rw [certificate,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hv
  rcases hv with hv|⟨hr,hv⟩
  · exact ⟨G,hG,P,false,hc,hv,fun h => False.elim (by contradiction)⟩
  obtain ⟨J,hJ,hc',he'⟩ := place_last (hG.nodup_iff.mpr hnd) (hc.trans hr)
  exact ⟨J,hJ.trans hG,P,true,hc'.trans hc,hv,he'⟩

#print axioms profile_mem
#print axioms lift_permutation
#print axioms from_table
end FiveColours
