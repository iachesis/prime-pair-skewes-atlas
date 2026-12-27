import Replay.Gap760Part2

namespace Crossing.Replay.Gap760Part3

def run := piece 760 53143431919 131072 65536 Gap760Part2.stop
-- Native evaluation of this fixed 2^34-position witness can exhaust elaborator fuel.
set_option maxHeartbeats 0 in
def stop : State := state (eval% counters run)
theorem transition : run = some stop := by native_decide

theorem reached : Prefix 760 53143431919 196608 stop :=
  extend Gap760Part2.reached (n := 65536) transition

#print axioms reached

end Crossing.Replay.Gap760Part3
