import Replay.Gap414Part1

namespace Crossing.Replay.Gap414Part2

def run := piece 414 51318171287 65536 65536 Gap414Part1.stop
-- Native evaluation of this fixed 2^34-position witness can exhaust elaborator fuel.
set_option maxHeartbeats 0 in
def stop : State := state (eval% counters run)
theorem transition : run = some stop := by native_decide

theorem reached : Prefix 414 51318171287 131072 stop :=
  extend Gap414Part1.reached (n := 65536) transition

#print axioms reached

end Crossing.Replay.Gap414Part2
