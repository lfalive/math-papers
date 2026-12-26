import Scale389
import Mathlib.Tactic.IntervalCases
namespace WoW389.Batch
open SimpleGraph Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem row4 : Row 4 698 319 31 8 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row5 : Row 5 940 344 33 9 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row6 : Row 6 1207 369 35 9 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row7 : Row 7 1500 395 36 11 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row8 : Row 8 1819 418 37 12 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row9 : Row 9 2162 444 38 13 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row10 : Row 10 2531 474 39 14 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row11 : Row 11 2922 486 39 17 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row12 : Row 12 3346 518 40 17 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row13 : Row 13 3788 550 41 16 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row14 : Row 14 4261 565 41 19 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row15 : Row 15 4750 612 42 19 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row16 : Row 16 5280 621 42 21 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

theorem row17 : Row 17 5818 632 42 24 := by
  constructor <;> norm_num [slope,rate,series,stream,offset]

def sizeMin : ℕ → ℕ
  | 4 => 698
  | 5 => 940
  | 6 => 1207
  | 7 => 1500
  | 8 => 1819
  | 9 => 2162
  | 10 => 2531
  | 11 => 2922
  | 12 => 3346
  | 13 => 3788
  | 14 => 4261
  | 15 => 4750
  | 16 => 5280
  | 17 => 5818
  | _ => 0

def lowFactor : ℕ → ℕ
  | 4 => 319
  | 5 => 344
  | 6 => 369
  | 7 => 395
  | 8 => 418
  | 9 => 444
  | 10 => 474
  | 11 => 486
  | 12 => 518
  | 13 => 550
  | 14 => 565
  | 15 => 612
  | 16 => 621
  | 17 => 632
  | _ => 0

theorem lookup {q : ℕ} (hl : 4 ≤ q) (hu : q ≤ 17) :
    ∃ t k, Row q (sizeMin q) (lowFactor q) t k := by
  interval_cases q
  · exact ⟨_,_,row4⟩
  · exact ⟨_,_,row5⟩
  · exact ⟨_,_,row6⟩
  · exact ⟨_,_,row7⟩
  · exact ⟨_,_,row8⟩
  · exact ⟨_,_,row9⟩
  · exact ⟨_,_,row10⟩
  · exact ⟨_,_,row11⟩
  · exact ⟨_,_,row12⟩
  · exact ⟨_,_,row13⟩
  · exact ⟨_,_,row14⟩
  · exact ⟨_,_,row15⟩
  · exact ⟨_,_,row16⟩
  · exact ⟨_,_,row17⟩

theorem necessary {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    (hl : 4 ≤ quart G) (hu : quart G ≤ 17) :
    sizeMin (quart G) * mult G + lowFactor (quart G) * (low G).card <
      100 * Fintype.card V := by
  obtain ⟨t,k,h⟩ := lookup hl hu
  exact threshold G hc hn hf rfl h
end
end WoW389.Batch
#print axioms WoW389.Batch.necessary
