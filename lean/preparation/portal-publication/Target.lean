import Mathlib

inductive CaldwellPathTree where
  | node (label : ℕ) (children : List CaldwellPathTree)

noncomputable def caldwellPaths : CaldwellPathTree → ℕ → ℕ → ℕ
  | .node a _, 0, k => if a = k then 1 else 0
  | .node _ cs, r + 1, k => (cs.map (fun c => caldwellPaths c r k)).sum
termination_by structural _ r _ => r

noncomputable def caldwellGrow (n : ℕ) (t : CaldwellPathTree) : CaldwellPathTree :=
  CaldwellPathTree.rec (motive_1 := fun _ => CaldwellPathTree) (motive_2 := fun _ => List CaldwellPathTree)
    (fun a cs gs => .node a (gs ++
      List.replicate (∑ r ∈ Finset.range (n + 1), caldwellPaths (.node a cs) r n * 2 / 2 ^ r)
        (.node (n + 1) []))) [] (fun _ _ g gs => g :: gs) t

noncomputable def caldwellGraph : ℕ → CaldwellPathTree
  | 0 => .node 0 []
  | n + 1 => caldwellGrow n (caldwellGraph n)

noncomputable def caldwellPathsFrom (t : CaldwellPathTree) (r v k : ℕ) : ℕ :=
  CaldwellPathTree.rec (motive_1 := fun _ => ℕ) (motive_2 := fun _ => List ℕ)
    (fun a cs ps => (if a = v then caldwellPaths (.node a cs) r k else 0) + ps.sum)
    [] (fun _ _ p ps => p :: ps) t

noncomputable def caldwellK (r v n : ℕ) := caldwellPathsFrom (caldwellGraph n) r v n

def wishpool_target_prop : Prop :=
  ∀ n r v : ℕ, 0 < r → r + v ≤ n + 1 →
    (caldwellK r v (n + 1) : ℚ) =
      ∑ i ∈ Finset.range (n + 1 - r - v + 1),
        (2 / 2 ^ i : ℚ) * (caldwellK (r - 1 + i) v n : ℚ)
