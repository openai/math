module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
# Panoramas

A simultaneous family of secants from a product system into ultralimits
of the unary wires. We track a family only when the observations at **all**
angles agree. This gives us arrow traces without any choice of active leg.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open scoped Ac
open Filter Topology

variable {C : Ac.{0}} [Tensor C]

/-- A panorama. `S` is our product view, and `T` is unary.
The same ultrafilter is used at every angle. -/
structure Panorama (S T : Scope C) (ι Ω : Type) where
  U : UFrame ℕ
  system : WireSys C
  Q : WireSys.UL U (fun _ => T.sys) system
  z : ι → ℕ → Ω
  e : ι → S.sys.Emb system
  inhabited : Nonempty ι

namespace Panorama

variable {S T : Scope C} {ι Ω : Type} {X Y : C}
  (P : Panorama S T ι Ω)

/-- Seeing a cut. -/
def Sees (x : S.Cut X) (y : Ω → T.Cut X) : Prop :=
  ∀ i, P.e i x = P.Q.cls (fun m => y (P.z i m))

/-- Seeing an arrow. -/
def Tracks (f : S.A X Y) (g : Ω → T.A X Y) : Prop :=
  P.Sees (S.graph f) (fun w => T.graph (g w))

/-- A visible arrow family. -/
def Visible (g : Ω → T.A X Y) : Prop :=
  ∃ f, P.Tracks f g

/-- At all angles. -/
def Often (p : Ω → Prop) : Prop := ∀ i, ∀ᶠ m in P.U.f, p (P.z i m)

end Panorama

end OAI.NumberTheory.Langlands.HeckeLFunctions
