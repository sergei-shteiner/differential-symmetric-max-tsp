import OrdinaryColors

/-! A constructive check for the isolated pair of square kites with two
cross links being moved. City numbers are u,v,w,z in the first square
and u,v,w,z in the second. Deleting the side uz in *both* squares gives
three path classes in the first graph and two in the second. -/
namespace OrdinarySquareSwitch
open OrdinaryColors PathSplice

def rims : List Edge := [(0,1),(1,2),(2,3),(0,3),(4,5),(5,6),(6,7),(4,7)]
def matching : List Edge := [(0,1),(2,3),(4,5),(6,7)]
def outside : List Edge := [(1,4),(3,4),(0,5),(0,7)]
def exchangeIn : List Edge := [(3,4),(0,7)]
def exchangeOut : List Edge := [(0,3),(4,7)]

def three : List Forest := [
  [.chain 3 [2,1,0,7,6,5] 4],
  [.chain 0 [1,2,3,4,5,6] 7],
  [.chain 1 [0,3] 2, .chain 5 [4,7] 6]]
def two : List Forest := [
  [.chain 2 [3,0,1,4] 5, .chain 6 [] 7],
  [.chain 1 [0,5,4,7] 6, .chain 2 [] 3]]

def removeOnce (bag xs : List Edge) := xs.foldl (fun acc e => acc.erase e) bag

theorem repaired : ((three ++ two).all (fun f => (cities f).isPerm (List.range 8))) = true ∧
    (three.flatMap classEdges).Perm (removeOnce (rims ++ rims ++ matching) exchangeOut ++ exchangeIn) ∧
    (two.flatMap classEdges).Perm (removeOnce (outside ++ matching ++ matching) exchangeIn ++ exchangeOut) := by
  decide

/-- All edge copies survive across the five classes, independently of prices. -/
theorem conservation : ((three ++ two).flatMap classEdges).Perm
    (rims ++ rims ++ matching ++ matching ++ (outside ++ matching)) := by decide

end OrdinarySquareSwitch
#print axioms OrdinarySquareSwitch.repaired
#print axioms OrdinarySquareSwitch.conservation
