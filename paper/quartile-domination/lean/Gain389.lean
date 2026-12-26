import Curve389
import Tables389
namespace WoW389.Batch
open SimpleGraph Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem ready31 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 768^63*1000^m) : Certified 31 m y :=
  ⟨768,by decide,by decide,by decide +kernel,h⟩

private theorem ready32 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 735^63*1000^m) : Certified 32 m y :=
  ⟨735,by decide,by decide,by decide +kernel,h⟩

private theorem ready33 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 698^63*1000^m) : Certified 33 m y :=
  ⟨698,by decide,by decide,by decide +kernel,h⟩

private theorem ready34 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 655^63*1000^m) : Certified 34 m y :=
  ⟨655,by decide,by decide,by decide +kernel,h⟩

private theorem ready35 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 606^63*1000^m) : Certified 35 m y :=
  ⟨606,by decide,by decide,by decide +kernel,h⟩

private theorem ready36 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 550^63*1000^m) : Certified 36 m y :=
  ⟨550,by decide,by decide,by decide +kernel,h⟩

private theorem ready37 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 487^63*1000^m) : Certified 37 m y :=
  ⟨487,by decide,by decide,by decide +kernel,h⟩

private theorem ready38 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 417^63*1000^m) : Certified 38 m y :=
  ⟨417,by decide,by decide,by decide +kernel,h⟩

private theorem ready39 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 341^63*1000^m) : Certified 39 m y :=
  ⟨341,by decide,by decide,by decide +kernel,h⟩

private theorem ready40 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 261^63*1000^m) : Certified 40 m y :=
  ⟨261,by decide,by decide,by decide +kernel,h⟩

private theorem ready41 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 181^63*1000^m) : Certified 41 m y :=
  ⟨181,by decide,by decide,by decide +kernel,h⟩

private theorem ready42 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 108^63*1000^m) : Certified 42 m y :=
  ⟨108,by decide,by decide,by decide +kernel,h⟩

private theorem ready43 {m y : ℕ}
    (h : 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ 50^63*1000^m) : Certified 43 m y :=
  ⟨50,by decide,by decide,by decide +kernel,h⟩

theorem fit5 : Fit 5 961 244 31 7 10 9 157 299 := by
  have h0 := nil 9 31
  have h1 := extend h0 (ready32 (m:=9) (y:=115) (by decide +kernel))
  have h2 := extend h1 (ready33 (m:=9) (y:=80) (by decide +kernel))
  have h3 := extend h2 (ready34 (m:=9) (y:=51) (by decide +kernel))
  have h4 := extend h3 (ready35 (m:=9) (y:=30) (by decide +kernel))
  have h5 := extend h4 (ready36 (m:=9) (y:=15) (by decide +kernel))
  have h6 := extend h5 (ready37 (m:=9) (y:=6) (by decide +kernel))
  have h7 := extend h6 (ready38 (m:=9) (y:=2) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready31 (by decide +kernel),h7,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit6 : Fit 6 1237 268 33 6 10 12 151 258 := by
  have h0 := nil 12 33
  have h1 := extend h0 (ready34 (m:=12) (y:=108) (by decide +kernel))
  have h2 := extend h1 (ready35 (m:=12) (y:=72) (by decide +kernel))
  have h3 := extend h2 (ready36 (m:=12) (y:=43) (by decide +kernel))
  have h4 := extend h3 (ready37 (m:=12) (y:=22) (by decide +kernel))
  have h5 := extend h4 (ready38 (m:=12) (y:=10) (by decide +kernel))
  have h6 := extend h5 (ready39 (m:=12) (y:=3) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready33 (by decide +kernel),h6,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit7 : Fit 7 1537 289 34 6 12 15 169 289 := by
  have h0 := nil 15 34
  have h1 := extend h0 (ready35 (m:=15) (y:=122) (by decide +kernel))
  have h2 := extend h1 (ready36 (m:=15) (y:=81) (by decide +kernel))
  have h3 := extend h2 (ready37 (m:=15) (y:=48) (by decide +kernel))
  have h4 := extend h3 (ready38 (m:=15) (y:=25) (by decide +kernel))
  have h5 := extend h4 (ready39 (m:=15) (y:=10) (by decide +kernel))
  have h6 := extend h5 (ready40 (m:=15) (y:=3) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready34 (by decide +kernel),h6,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit8 : Fit 8 1860 306 35 6 12 18 173 283 := by
  have h0 := nil 18 35
  have h1 := extend h0 (ready36 (m:=18) (y:=123) (by decide +kernel))
  have h2 := extend h1 (ready37 (m:=18) (y:=80) (by decide +kernel))
  have h3 := extend h2 (ready38 (m:=18) (y:=46) (by decide +kernel))
  have h4 := extend h3 (ready39 (m:=18) (y:=23) (by decide +kernel))
  have h5 := extend h4 (ready40 (m:=18) (y:=9) (by decide +kernel))
  have h6 := extend h5 (ready41 (m:=18) (y:=2) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready35 (by decide +kernel),h6,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit9 : Fit 9 2205 346 37 5 14 21 115 134 := by
  have h0 := nil 21 37
  have h1 := extend h0 (ready38 (m:=21) (y:=72) (by decide +kernel))
  have h2 := extend h1 (ready39 (m:=21) (y:=39) (by decide +kernel))
  have h3 := extend h2 (ready40 (m:=21) (y:=17) (by decide +kernel))
  have h4 := extend h3 (ready41 (m:=21) (y:=5) (by decide +kernel))
  have h5 := extend h4 (ready42 (m:=21) (y:=1) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready37 (by decide +kernel),h5,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit10 : Fit 10 2583 353 37 5 15 25 163 225 := by
  have h0 := nil 25 37
  have h1 := extend h0 (ready38 (m:=25) (y:=110) (by decide +kernel))
  have h2 := extend h1 (ready39 (m:=25) (y:=66) (by decide +kernel))
  have h3 := extend h2 (ready40 (m:=25) (y:=33) (by decide +kernel))
  have h4 := extend h3 (ready41 (m:=25) (y:=13) (by decide +kernel))
  have h5 := extend h4 (ready42 (m:=25) (y:=3) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready37 (by decide +kernel),h5,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit11 : Fit 11 2984 382 38 5 17 29 149 182 := by
  have h0 := nil 29 38
  have h1 := extend h0 (ready39 (m:=29) (y:=96) (by decide +kernel))
  have h2 := extend h1 (ready40 (m:=29) (y:=54) (by decide +kernel))
  have h3 := extend h2 (ready41 (m:=29) (y:=24) (by decide +kernel))
  have h4 := extend h3 (ready42 (m:=29) (y:=7) (by decide +kernel))
  have h5 := extend h4 (ready43 (m:=29) (y:=1) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready38 (by decide +kernel),h5,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit12 : Fit 12 3410 409 39 4 17 33 128 131 := by
  have h0 := nil 33 39
  have h1 := extend h0 (ready40 (m:=33) (y:=76) (by decide +kernel))
  have h2 := extend h1 (ready41 (m:=33) (y:=38) (by decide +kernel))
  have h3 := extend h2 (ready42 (m:=33) (y:=14) (by decide +kernel))
  have h4 := extend h3 (ready43 (m:=33) (y:=3) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready39 (by decide +kernel),h4,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit13 : Fit 13 3858 441 40 3 17 37 101 82 := by
  have h0 := nil 37 40
  have h1 := extend h0 (ready41 (m:=37) (y:=54) (by decide +kernel))
  have h2 := extend h1 (ready42 (m:=37) (y:=22) (by decide +kernel))
  have h3 := extend h2 (ready43 (m:=37) (y:=6) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready40 (by decide +kernel),h3,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit14 : Fit 14 4337 450 40 3 19 42 133 123 := by
  have h0 := nil 42 40
  have h1 := extend h0 (ready41 (m:=42) (y:=77) (by decide +kernel))
  have h2 := extend h1 (ready42 (m:=42) (y:=35) (by decide +kernel))
  have h3 := extend h2 (ready43 (m:=42) (y:=11) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready40 (by decide +kernel),h3,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit15 : Fit 15 4839 492 41 2 20 47 101 68 := by
  have h0 := nil 47 41
  have h1 := extend h0 (ready42 (m:=47) (y:=50) (by decide +kernel))
  have h2 := extend h1 (ready43 (m:=47) (y:=18) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready41 (by decide +kernel),h2,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit16 : Fit 16 5363 500 41 2 22 52 126 93 := by
  have h0 := nil 52 41
  have h1 := extend h0 (ready42 (m:=52) (y:=67) (by decide +kernel))
  have h2 := extend h1 (ready43 (m:=52) (y:=26) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready41 (by decide +kernel),h2,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

theorem fit17 : Fit 17 5915 544 42 1 21 58 89 38 := by
  have h0 := nil 58 42
  have h1 := extend h0 (ready43 (m:=58) (y:=38) (by decide +kernel))
  refine ⟨by decide,by decide,by decide,ready42 (by decide +kernel),h1,?_,?_,?_⟩
  all_goals norm_num [adjusted,slope,rate,series,stream,offset]

def sharperSize : ℕ → ℕ
  | 5 => 961
  | 6 => 1237
  | 7 => 1537
  | 8 => 1860
  | 9 => 2205
  | 10 => 2583
  | 11 => 2984
  | 12 => 3410
  | 13 => 3858
  | 14 => 4337
  | 15 => 4839
  | 16 => 5363
  | 17 => 5915
  | _ => 0

def sharperLow : ℕ → ℕ
  | 5 => 244
  | 6 => 268
  | 7 => 289
  | 8 => 306
  | 9 => 346
  | 10 => 353
  | 11 => 382
  | 12 => 409
  | 13 => 441
  | 14 => 450
  | 15 => 492
  | 16 => 500
  | 17 => 544
  | _ => 0

theorem menu {q : ℕ} (hl : 5 ≤ q) (hu : q ≤ 17) :
    ∃ t l k m y z, Fit q (sharperSize q) (sharperLow q) t l k m y z ∧
    100*m ≤ sizeMin q := by
  interval_cases q
  · exact ⟨_,_,_,_,_,_,fit5,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit6,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit7,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit8,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit9,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit10,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit11,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit12,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit13,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit14,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit15,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit16,by decide⟩
  · exact ⟨_,_,_,_,_,_,fit17,by decide⟩

theorem stronger {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) (hl : 5 ≤ quart G) (hu : quart G ≤ 17) :
    sharperSize (quart G)*mult G + sharperLow (quart G)*(low G).card <
      100*Fintype.card V := by
  obtain ⟨t,l,k,m,y,z,h,hm⟩ := menu hl hu
  have hh := necessary G hc hn hf (by omega) hu
  have h1 := Nat.mul_le_mul_right (mult G) hm
  rw [mul_assoc] at h1
  exact sharpen G hc hn hf rfl h (by omega)
end
end WoW389.Batch
#print axioms WoW389.Batch.stronger
