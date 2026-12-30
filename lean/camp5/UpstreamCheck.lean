import E600
import FormalConjectures.ErdosProblems.«600»

/-! # Definitional checks against the pinned threshold and both limit statements -/

open Filter
open scoped Classical Topology

namespace Erdos600.Structural

theorem predicate_agrees : Erdos600.Structural.Erdos600Prop = Erdos600.Erdos600Prop := rfl
theorem threshold_agrees : Erdos600.Structural.eFunction = Erdos600.eFunction := rfl

theorem first_statement :
    (type_of% @Erdos600.erdos_600.parts.i) =
      (∀ r : ℕ, 2 ≤ r → Tendsto (fun n ↦
        (Structural.eFunction n (r+1) : ℝ) - (Structural.eFunction n r : ℝ)) atTop atTop) := rfl

theorem second_statement :
    (type_of% @Erdos600.erdos_600.parts.ii) =
      (∀ r : ℕ, 2 ≤ r → Tendsto (fun n ↦
        (Structural.eFunction n (r+1) : ℝ) / (Structural.eFunction n r : ℝ)) atTop (𝓝 1)) := rfl

end Erdos600.Structural
