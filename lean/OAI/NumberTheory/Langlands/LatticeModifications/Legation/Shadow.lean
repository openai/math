module

public import OAI.NumberTheory.Langlands.LatticeModifications.Daisle

/-!
# A specialization-shadow criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open Supply Tender _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {X Y Z : WireSys B.N} {D : Type}

abbrev behind (r : Row S Z) (g : X.Emb Z) : Row S X :=
  { r with turn := r.turn.comp g }

structure Shadow (f : Face) (q : Quote S Y) (k : Y.Spec Z) (g : X.Emb Z)
    (r : D → Row S Z) (d : D) : Prop where
  sched (i) : (r i).t.sched = (r d).t.sched
  supple {I} (U : UFrame I) : Supple (fun _ => q) U f
  transfers {I} (U : UFrame I) {A z} : Rate U f A z → ∀ y,
    Pass (fun _ => q) U A z y → ∀ i, (r i).Wins U A z (fun j => k.sp (y j))
  earns {I} (U : UFrame I) {A z} : Rate U f A z →
    ∃ y x, Pass (fun _ => q) U A z y ∧ (behind (r d) g).Wins U A z x ∧
      ∀ᶠ j in U.f, k.sp (y j) ≤ g (x j)

end OAI.NumberTheory.Langlands.LatticeModifications.Legation
