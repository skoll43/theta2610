import LBridge

/-! Small regression cases for the sparse input checks. -/
namespace Db666.ThetaT.LBatch.Tests

def a : Clause := [posLit 4, negLit 12]
def b : Clause := [negLit 7]
def c : Clause := [negLit 9, posLit 6, posLit 100]

example : fits [a,b,c] 22 [(22,a),(24,c)] = true := by decide +kernel
example : fits [a,b,c] 22 [(23,a)] = false := by decide +kernel
example : fits [a,b,c] 22 [(21,a)] = false := by decide +kernel
example : fits [a,b,c] 22 [(22,a),(22,a)] = false := by decide +kernel
example : fits [a,b,c] 22 [(24,c),(23,b)] = false := by decide +kernel
example : fits [a,b,c] 22 [(22,[posLit 4,posLit 12])] = false := by decide +kernel
example : fits [a,b,c] 22 [(24,c.reverse)] = false := by decide +kernel
example : fits [a,b,c] 22 [(25,c)] = false := by decide +kernel
example : (Source.pair false 0 0).fastRead = none := by decide +kernel
example : (Source.pair true 45 0).fastRead = none := by decide +kernel
example : (Source.leg false 0 0 1 2).fastRead = none := by decide +kernel
example : triSource.length = 6 := by decide +kernel

end Db666.ThetaT.LBatch.Tests
