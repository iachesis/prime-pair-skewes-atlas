import Replay.Rows495

namespace Crossing.Replay.Gap954Part1

def run := piece 954 87381199643 0 65536 ⟨0,0⟩
-- Native evaluation of this fixed 2^34-position witness can exhaust elaborator fuel.
set_option maxHeartbeats 0 in
def stop : State := state (eval% counters run)
theorem transition : run = some stop := by native_decide

theorem reached : Prefix 954 87381199643 65536 stop :=
  extend (first 954 87381199643) (n := 65536) transition

#print axioms reached

end Crossing.Replay.Gap954Part1
