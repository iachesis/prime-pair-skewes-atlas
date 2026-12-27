import Replay.Rows492
import Replay.Split

namespace Crossing.Replay.Gap340Part1

def run := piece 340 31443064297 0 65536 ⟨0,0⟩
-- Native evaluation of this fixed 2^34-position witness can exhaust elaborator fuel.
set_option maxHeartbeats 0 in
def stop : State := state (eval% counters run)
theorem transition : run = some stop := by native_decide

theorem reached : Prefix 340 31443064297 65536 stop :=
  extend (first 340 31443064297) (n := 65536) transition

#print axioms reached

end Crossing.Replay.Gap340Part1
