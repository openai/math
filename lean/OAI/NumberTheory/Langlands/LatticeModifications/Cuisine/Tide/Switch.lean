module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker

/-!
# Switching along neutral paths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply

open Stereo

variable [Serre.Available.{0}] {I : Type} {M : Machine I}
variable {p : Lamps M} {Z : Type}

abbrev Switching (s : Station I) (t : Twin) (r : Recipe s.U p Z) (wide : Qty → Prop) :=
  Switch s r wide True (Tandem s p {t.x} {t.y})

abbrev Async (s : Station I) (t : Twin) (r : Recipe s.U p Z) (wide : Qty → Prop) :=
  Switch s r wide False (Tandem s p {t.x} {t.y})

abbrev UAsync (s : Station I) (r : Recipe s.U p Z) (wide : Qty → Prop) :=
  Switch s r wide False (Swarm s)

theorem Async.switching {s : Station I} {t : Twin} {r : Recipe s.U p Z} {wide}
    (h : Async s t r wide) : Switching s t r wide :=
  Switch.mono h (fun _ => id) (fun _ => trivial) (fun _ _ => id)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
