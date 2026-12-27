import Crossing.Data

namespace Crossing

def requiredGaps := (List.range 496).map (fun i => 10 + 2*i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem coverage : certificates.map Prod.fst = requiredGaps := by decide +kernel

#print axioms coverage
end Crossing
