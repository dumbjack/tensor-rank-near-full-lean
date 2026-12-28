module

public import Mathlib

/-!
# Maximal CP Rank of Near-Full Complex 3-Tensors

Target theorem from DeepMind `formal-conjectures`:
`FormalConjectures/Arxiv/0805.3777/TensorRank.lean` (`Arxiv.«0805.3777».isMaxRank_of_le_min`).
-/

@[expose] public section

namespace Arxiv.«0805.3777»

/--
`IsMaxRank ds r` says that `r` is the maximal rank of a complex tensor of format `ds`: every such
tensor has rank at most `r`, and some tensor has rank `r`.
-/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

/-- For $u \leq \min(4, m)$ the maximal rank of an $m \times n \times (mn - u)$ tensor is
$mn - \lceil u/2 \rceil$ [BFZ24, (4.24)]. -/
theorem isMaxRank_of_le_min {m n u : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) (hu : u ≤ min 4 m) :
    IsMaxRank [m, n, m * n - u] (m * n - u ⌈/⌉ 2) := by
  sorry

end Arxiv.«0805.3777»
