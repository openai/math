module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Echoes

/-!
# Echo in a single slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

variable {k : ℕ} {N : Stand r.v {k}} {X : Role U r}

lemma echo [U.CI] [HasStucco.{u} S] (pier : Pier.{u} f l)
    (b : Audio f C P v) (stall : X.Stall N) :
    X.Echoes b N := by
  intro j s z hz radius hp h
  rw [Subsingleton.elim j (one k)]
  let n := N.atSlot (one k)
  have eq : N.jobs r X.A v.width z = X.bay n (n.tower v.width (only z)) := by
    rw [bay_tower]
    conv_lhs => rw [← stand_only N]
    exact Plinth.stand_jobs _ _ _ stall.visit.mem _ _
  have e : N.arrived r X.A (one k) v.width z radius =
      X.bay n (n.germs v.width (only z) radius) := by
    unfold Stand.arrived
    rw [eq]
    ext
    constructor
    · rintro ⟨⟨t, hk, a, -⟩, germ⟩
      exact ⟨t, hk, a, germ hk⟩
    · rintro ⟨t, hk, a, germ⟩
      exact ⟨⟨t, hk, a, n.germs_subset _ _ _ _ germ⟩, fun _ => germ⟩
  rw [e]
  exact sold_germ (pier.studio U r) pier.ok stall
    (ready_band pier b stall).rich hz (.of_forall hp) s h

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
