module

public import OAI.NumberTheory.Langlands.CubeRotor

/-!
# Rotor theorem API without unit

The same rotor theorem as for unital actions. This saves unit bureaucracy
for windows where we work with a semigroupal evaluation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- Action without unit. -/
structure SemiAct (C N : Ac) [Tensor N] extends BiAF C N C where
  assoc : ∀ X a b, IsoA (obj (obj X a) b) (obj X (a ⊗ₒ b))
  assoc_nat : ∀ {X X' a a' b b'}
    (f : Mor X X') (g : Mor a a') (h : Mor b b'),
    map (map f g) h ≫ₐ (assoc _ _ _).hom =
    (assoc _ _ _).hom ≫ₐ map f (g ⊗ₐ h)

universe u v
variable {N : Ac.{u}} {C : Ac.{v}} [Tensor N]

instance : CoeFun (SemiAct C N) (fun _ => C → N → C) := ⟨fun S => S.obj⟩

/-- Forget unit. -/
def ActionA.semi (S : ActionA C N) : SemiAct C N := { S with }

namespace SemiAct

structure Coherent (S : SemiAct C N) : Prop where
  pentagon : ∀ X a b c,
    S.map (S.assoc X a b).hom (aid c) ≫ₐ (S.assoc _ _ _).hom ≫ₐ
      S.map (aid _) (tAssoc a b c).hom =
    (S.assoc (S X a) b c).hom ≫ₐ (S.assoc _ _ _).hom

variable (S : SemiAct C N) {X Z : C} {Y E F : N}

/-- Insert a multiplier as the right input of `f`. -/
def insert (g : Mor E (Y ⊗ₒ F)) (f : Mor (S X Y) Z) :
    Mor (S X E) (S Z F) :=
  S.map (aid X) g ≫ₐ (S.assoc ..).inv ≫ₐ S.map f (aid F)

/-- A pencil with one block depending linearly on a multiplier. -/
def pencil {X' Z' : C} (g : Mor E (Y ⊗ₒ F))
    (a : Mor X Z) (b : Mor X' Z') (f : Mor (S X Y) Z') :=
  bip.lower (S.map a (aid E)) (S.map b (aid F)) (S.insert g f)

/-- Append a carried factor `E` to `f`, presenting it on the input side
*before* `Y`. -/
def carried (f : Mor (S X Y) Z) (E : N) : Mor (S (S X E) Y) (S Z E) :=
  (S.assoc ..).hom ≫ₐ S.insert (tBraid ..).hom f

variable [Abel C]

/-- Scaling action as needed for the rotor theorem. -/
structure RotorSpec (r : N → ℝ) (ℓ : Length C ℝ) : Prop where
  rank : Spigot.IsRank r
  coherent : S.Coherent
  right_exact : ∀ Y, (S.right Y).Exact
  len (X : C) (Y : N) : ℓ (S X Y) = ℓ X * r Y

/-- Hall rectangle on a possibly extended pencil. -/
def Hall (f : Mor (S X Y) Z) (U : Sb X) (V : Sb Z) : Prop :=
  f.push ((S.right Y).sub U) ≤ V

end SemiAct

/-- Rotor conclusions for a fixed hot `v` with carrier of rank one. -/
structure SemiRotorTheorem [Abel C] (S : SemiAct C N) (r : N → ℝ)
    (ℓ : Length C ℝ) {Y : N} (v : Spigot Y) : Prop where
  hall {X Z : C} (f : Mor (S X Y) Z) {ε : ℝ} (he : 0 < ε) :
    ∃ (E : N) (U : Sb (S X E)) (V : Sb (S Z E)), 0 < r E ∧
      S.Hall (S.carried f E) U V ∧
      ℓ (S X E) - ℓ.sb U + ℓ.sb V ≤ (ℓ.rk (S.insert v.val f) + ε) * r E
  dominates {X Z : C} (f : Mor (S X Y) Z)
      {E F : N} (g : Mor E (Y ⊗ₒ F)) (hE : r E = 1) (hF : r F = 1) :
    ℓ.rk (S.insert g f) ≤ ℓ.rk (S.insert v.val f)
  pencil {X X' Z Z' : C} (a : Mor X Z) (b : Mor X' Z') (f : Mor (S X Y) Z')
      {E F : N} (g : Mor E (Y ⊗ₒ F)) (hE : r E = 1) (hF : r F = 1) :
    ℓ.rk (S.pencil g a b f) ≤ ℓ.rk (S.pencil v.val a b f)

/-- Rotor theorem, uniformly over categories. -/
class SemiRotorKit : Prop where
  rotor {N : Ac.{u}} {C : Ac.{v}} [Tensor N] [Abel C] {S : SemiAct C N}
      {r : N → ℝ} {ℓ : Length C ℝ} (spec : S.RotorSpec r ℓ)
      {Y : N} {v : Spigot Y} (hv : v.Rotor r) :
    SemiRotorTheorem S r ℓ v

theorem ActionA.RotorSpec.semi [Abel C] {S : ActionA C N} {r} {ℓ}
    (h : S.RotorSpec r ℓ) : S.semi.RotorSpec r ℓ where
  rank := h.rank
  coherent := ⟨h.coherent.pentagon⟩
  right_exact := h.right_exact
  len := h.len

theorem SemiRotorKit.unital (kit : SemiRotorKit.{u,v}) : RotorKit.{u,v} where
  rotor σ := fun hv =>
    let rot := kit.rotor σ.semi hv
    ⟨fun f => rot.hall f, fun f => rot.dominates f, fun a b f => rot.pencil a b f⟩

end OAI.NumberTheory.Langlands
