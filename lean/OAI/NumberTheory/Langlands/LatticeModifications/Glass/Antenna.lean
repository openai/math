module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Resonant
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Solo
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Stall

/-!
# Horn arrays in one-slot settings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Crystal Station Plinth

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {k : ℕ}

/-- Authority for any setting of the turn, valid even across audiences. -/
structure Live (f : Fleet R p) (U : UFrame I) (N : Plinth r.v k)
    (β : I → ℝ) (z : Dance S) (η : ℝ) (G : N.Grille) : Prop where
  rise : CanRise N.cone z η
  root : G.Rooted U β z
  gate (D) : r.ReelTest U f k N D → Gate N.cone (fun x => D (N.tower β x))
  fire (D) : r.ReelTest U f k N D →
    ∀ w, (∀ᶠ i in U.f, w i ∈ N.cone) → G.Entails U β z η w D

lemma get_live {f : Fleet R p} (chip : r.Chisel U (r.ReelTest U f))
    {N : Plinth r.v k} (good : N.Good U (r.v0.tariff k))
    {β} (pos : ∀ᶠ i in U.f, 0 < β i) {z η} (rise : CanRise N.cone z η) :
    ∃ G, Live f U N β z η G := by
  obtain ⟨G, rt, h⟩ := (chip k _ good _ pos).turn rise
  exact ⟨G, rise, rt, (chip k _ good _ pos).gate, h⟩

/-- Packaged single-slot engagement. -/
structure Role.Visit (X : Role U r) (N : Plinth r.v k) : Prop where
  active : X.active
  slots : X.A.slots = {k}
  good : N.Good U (r.v0.tariff k)
  staff : N.Staffed r X.A U

omit [GenericKit.{0}] in
lemma Role.Stall.visit {X : Role U r} {N : Stand r.v {k}} (h : X.Stall N) :
    X.Visit (N.atSlot (one k)) :=
  ⟨h.active, h.slots, h.good (one k), h.staff.2 (one k)⟩

omit [GenericKit.{0}] in
lemma Role.Visit.mem {X : Role U r} {N : Plinth r.v k} (h : X.Visit N) :
    k ∈ X.A.slots :=
  h.slots.ge (by simp)

omit [GenericKit.{0}] in
lemma Role.Visit.stall {X : Role U r} {N : Plinth r.v k} (h : X.Visit N) :
    X.Stall N.stand := by
  refine ⟨h.active, fun j => ?_, h.slots, fun j => ?_⟩ <;>
    rw [Subsingleton.elim j (one k)]
  · exact h.good
  · exact h.staff

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
