module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Roof
public import OAI.NumberTheory.Langlands.LatticeModifications.Morn
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.Transverse.Balance

/-!
# Point-job approval for an actual outpost

Inputs to deletion (Alabaster):
* **all words** have valid costs and passive fills (using the offset variable);
* job upper bounds and radial gate, all depths, at a Fleck enjoying FirstLight;
* under Morn and Fits, payment at **one depth**;
* strong universal transverse maps for backdrop weight measured at
  this outpost (the weights match across arithmetic junctions).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Terrain Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]

namespace Backdrop

variable (B)

/-- Cost factor `e` from a passive word (independent of donor). -/
def surcharge (A : Badges) (z : Badge → ℕ) : ℝ :=
  ∏ b ∈ A, B.gears.cost b.chip ((lens z).micro b)

omit [GenericKit] [VelocityKit] in
lemma surcharge_pos (A z) : 0 < B.surcharge A z :=
  Finset.prod_pos fun _ _ => B.gears.cost_pos ..

end Backdrop

namespace Outpost

open CategoryTheory.Langlands

variable (o : Outpost B) (l : S.Scope o.p)

/-- Fill using a passive word on a given lot. No anchor condition. -/
def Feathers : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {T : I → Terrain l y} {t z A},
  let c := cap o T t z A
  let r := land T t z
  r.Valid U A → ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < 1 →
    ∃ K > (0 : ℝ), ∀ᶠ i in U.f,
      ∀ P : r.poses A i, P.Tier n →
        ∃ s : Finset (r.poses A i),
          let e := B.surcharge A (z i)
          (∀ Q ∈ s, Q.pair = P.pair ∧ r.Allows A n i Q) ∧
          s.card * c.mass i ≤ K * e ∧
          ∀ H : ℝ, 0 < H →
            (1-ε)*e*H ≤ rk (s.sup fun Q => genRed H (c.cut i Q))

variable [Serre.Available.{0}]

structure Bright (D : Daylight S) : Prop where
  feathers : o.Feathers l
  valid {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {T : I → Terrain l y} {t z A}
    [U.CI] :
    (land T t z).Valid U A → (cap o T t z A).Valid U
  roof {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {T : I → Terrain l y} {t z A k}
    {f : Fleck (fun i => (T i).venue) k} {x} {v : Viewport U} [U.CI]
    (h : (land T t z).Valid U A) :
    (y k).Ordinary → A.slots = {k} →
    S.clock.Native o.p ((y k).order false) f.blot.w → f.FirstLight U x →
    v.Macro → (lease o T t z A f).Roof (valid h) v
  shallow {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {T : I → Terrain l y} {t z A k}
    {f : Fleck (fun i => (T i).venue) k} {a j} [U.CI]
    (m : D.Morn U T t z A f a) :
    Fits A.face t → j ∈ Set.Ioo 0 a →
    ∃ (v : Viewport U), v.width = 1 ∧ ∃ d > 0,
      (lease o T t z A f).Paid (valid m.valid) v d j
  projects : Transverse.Strong o.sys.mass

end Outpost
end OAI.NumberTheory.Langlands.LatticeModifications
