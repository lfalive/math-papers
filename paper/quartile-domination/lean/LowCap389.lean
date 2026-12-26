import Caps389
namespace WoW389.Batch
open SimpleGraph Finset
set_option maxHeartbeats 4800000

def Limits (m a : ℕ) : Prop :=
  a ≤ 4 ∧ (4 ≤ m → a ≤ 3) ∧ (5 ≤ m → a ≤ 2) ∧ (12 ≤ m → a ≤ 1)

def GoodList (q t k : ℕ) : Prop :=
  Good q t k 3 5 ∧ Good q t k 4 4 ∧ Good q t k 5 3 ∧ Good q t k 12 2

theorem options {q : ℕ} (hl : 5 ≤ q) (hu : q ≤ 17) :
    ∃ t k, t < 50 ∧ 0 < k ∧ GoodList q t k := by
  interval_cases q
  · exact ⟨36,11,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨37,14,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨38,16,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨39,16,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨39,19,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨40,19,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨41,18,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨41,20,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨41,22,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨42,20,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨42,21,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨42,23,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩
  · exact ⟨42,25,by decide,by decide,by norm_num [GoodList,Good,excess,charge,slope,rate,series,stream,offset]⟩

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem low_cap (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    (hl : 4 ≤ quart G) (hu : quart G ≤ 17) : Limits (mult G) (low G).card := by
  have ha := low_le G hc hn
  unfold Limits
  by_cases hq : quart G = 4
  · by_cases h : 3 ≤ mult G
    · rw [(tight4 G hn hq h hf).1,card_empty]
      omega
    · omega
  obtain ⟨t,k,ht,hk,h₁,h₂,h₃,h₄⟩ := options (by omega : 5 ≤ quart G) hu
  refine ⟨?_,?_,?_,?_⟩
  · by_cases hm : 3 ≤ mult G
    · exact Nat.le_of_lt_succ (cap G hn hf rfl (by omega) ht hk (by decide) h₁ hm)
    · omega
  · intro hm
    exact Nat.le_of_lt_succ (cap G hn hf rfl (by omega) ht hk (by decide) h₂ hm)
  · intro hm
    exact Nat.le_of_lt_succ (cap G hn hf rfl (by omega) ht hk (by decide) h₃ hm)
  · intro hm
    exact Nat.le_of_lt_succ (cap G hn hf rfl (by omega) ht hk (by decide) h₄ hm)

def Last (q m a : ℕ) : Prop :=
  (q = 17 → a ≤ 1 ∧ (3 ≤ m → a = 0)) ∧
  (q = 16 → a ≤ 2 ∧ (3 ≤ m → a ≤ 1) ∧ (4 ≤ m → a = 0)) ∧
  (q = 15 → (3 ≤ m → a ≤ 1) ∧ (12 ≤ m → a = 0))

theorem last (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G) :
    Last (quart G) (mult G) (low G).card := by
  have hm := mult_ge G hc hn
  refine ⟨fun hq => ⟨?_,?_⟩,fun hq => ⟨?_,?_,?_⟩,fun hq => ⟨?_,?_⟩⟩
  · have h : Good 17 42 25 2 2 := by norm_num [Good,excess,charge,slope,rate,series,stream,offset]
    have := cap G hn hf hq (by decide) (by decide) (by decide) (by decide) h hm
    omega
  · intro hx
    have h : Good 17 42 25 3 1 := by norm_num [Good,excess,charge,slope,rate,series,stream,offset]
    have := cap G hn hf hq (by decide) (by decide) (by decide) (by decide) h hx
    omega
  · have h : Good 16 42 23 2 3 := by norm_num [Good,excess,charge,slope,rate,series,stream,offset]
    have := cap G hn hf hq (by decide) (by decide) (by decide) (by decide) h hm
    omega
  · intro hx
    have h : Good 16 42 23 3 2 := by norm_num [Good,excess,charge,slope,rate,series,stream,offset]
    have := cap G hn hf hq (by decide) (by decide) (by decide) (by decide) h hx
    omega
  · intro hx
    have h : Good 16 42 23 4 1 := by norm_num [Good,excess,charge,slope,rate,series,stream,offset]
    have := cap G hn hf hq (by decide) (by decide) (by decide) (by decide) h hx
    omega
  · intro hx
    have h : Good 15 42 21 3 2 := by norm_num [Good,excess,charge,slope,rate,series,stream,offset]
    have := cap G hn hf hq (by decide) (by decide) (by decide) (by decide) h hx
    omega
  · intro hx
    have h : Good 15 42 21 12 1 := by norm_num [Good,excess,charge,slope,rate,series,stream,offset]
    have := cap G hn hf hq (by decide) (by decide) (by decide) (by decide) h hx
    omega
end WoW389.Batch
#print axioms WoW389.Batch.low_cap
#print axioms WoW389.Batch.last
