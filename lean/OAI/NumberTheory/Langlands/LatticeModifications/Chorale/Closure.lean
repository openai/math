module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Choir
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Syllabus
import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Curtain
import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Pressure

/-!
# Stage show (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Glass
open Crystal.Singer

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {Z : Finset ℕ} {n : Type}
  {U : UFrame I} {r : Station I l y}
  [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {a : Audio f C P v}

theorem stageShow {m : Reservoir} (hm : Proficient.{u} m) (hc : Choir r a) :
    FrameVow r a (book m) := by
  exact vow pressure hm hc

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
