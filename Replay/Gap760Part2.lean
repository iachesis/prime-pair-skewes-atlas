import Replay.Gap760Part1

namespace Crossing.Replay.Gap760Part2

def run := piece 760 53143431919 65536 65536 Gap760Part1.stop
-- Native evaluation of this fixed 2^34-position witness can exhaust elaborator fuel.
set_option maxHeartbeats 0 in
def stop : State := state (eval% counters run)
theorem transition : run = some stop := by native_decide

theorem reached : Prefix 760 53143431919 131072 stop :=
  extend Gap760Part1.reached (n := 65536) transition

#print axioms reached

end Crossing.Replay.Gap760Part2
