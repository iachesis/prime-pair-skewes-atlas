import Replay.Rows493

namespace Crossing.Replay.Gap414Part1

def run := piece 414 51318171287 0 65536 ⟨0,0⟩
-- Native evaluation of this fixed 2^34-position witness can exhaust elaborator fuel.
set_option maxHeartbeats 0 in
def stop : State := state (eval% counters run)
theorem transition : run = some stop := by native_decide

theorem reached : Prefix 414 51318171287 65536 stop :=
  extend (first 414 51318171287) (n := 65536) transition

#print axioms reached

end Crossing.Replay.Gap414Part1
