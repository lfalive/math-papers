import Part0_389
import Part1_389
import Part2_389
import Part3_389
import Part4_389
import Part5_389
import Part6_389
import Part7_389
import Part8_389
import Part9_389
import Part10_389
import Part11_389
import Part12_389
import Part13_389
import Part14_389
import Part15_389
import Part16_389
import Part17_389
import Part18_389
import Part19_389
import Part20_389
import Part21_389
import Part22_389
import Part23_389
import Part24_389
import Part25_389
import Part26_389
import Part27_389
import Part28_389
import Part29_389
import Part30_389
open WoW389.Pri.Arith
namespace WoW389.Probe

set_option maxRecDepth 5000
set_option maxHeartbeats 200000000

def bank := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15 ++ (part16 ++ (part17 ++ (part18 ++ (part19 ++ (part20 ++ (part21 ++ (part22 ++ (part23 ++ (part24 ++ (part25 ++ (part26 ++ (part27 ++ (part28 ++ (part29 ++ (part30))))))))))))))))))))))))))))))
theorem bank_ok (s : Shape) (h : s ∈ bank) : ∃ c, s.check c = true := by
  simp only [bank,List.mem_append] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact part0_ok s h
  · exact part1_ok s h
  · exact part2_ok s h
  · exact part3_ok s h
  · exact part4_ok s h
  · exact part5_ok s h
  · exact part6_ok s h
  · exact part7_ok s h
  · exact part8_ok s h
  · exact part9_ok s h
  · exact part10_ok s h
  · exact part11_ok s h
  · exact part12_ok s h
  · exact part13_ok s h
  · exact part14_ok s h
  · exact part15_ok s h
  · exact part16_ok s h
  · exact part17_ok s h
  · exact part18_ok s h
  · exact part19_ok s h
  · exact part20_ok s h
  · exact part21_ok s h
  · exact part22_ok s h
  · exact part23_ok s h
  · exact part24_ok s h
  · exact part25_ok s h
  · exact part26_ok s h
  · exact part27_ok s h
  · exact part28_ok s h
  · exact part29_ok s h
  · exact part30_ok s h

#print axioms bank_ok
end WoW389.Probe
