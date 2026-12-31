import ColourThreshold

namespace FiveColours.Sieve
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked16 : checkBand 16 = true := by decide +kernel

#print axioms checked16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked17 : checkBand 17 = true := by decide +kernel

#print axioms checked17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked18 : checkBand 18 = true := by decide +kernel

#print axioms checked18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked19 : checkBand 19 = true := by decide +kernel

#print axioms checked19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked_extra : extraCheck = true := by decide +kernel

#print axioms checked_extra
end FiveColours.Sieve
