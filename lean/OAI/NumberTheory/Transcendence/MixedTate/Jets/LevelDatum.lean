module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Level
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Datum
public import OAI.NumberTheory.Transcendence.Groups.Arith.Defs


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open AlgebraicGeometry CategoryTheory Analytic Exponential.Siegel
open Groups Matrix
open scoped Matrix.Norms.Elementwise

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Stabilizers in the component act trivially on the component. -/
def ActionFree (G : Subgroup (GL n ℂ)) (x : HMap n) (Γ : Subgroup G) : Prop :=
  ∀ a ∈ Γ, ∀ y ∈ domain G x, conjH a.val y = y →
    ∀ z ∈ domain G x, conjH a.val z = z

/-- Dimension of Zariski closure over k (algebraic numbers). -/
def dimClosed {S : Var} (W : Set (pts S)) : WithBot ℕ∞ :=
  topologicalKrullDim ↥(closure ((fun s => s.1.support) '' W))

variable {G : Subgroup (GL n ℂ)} {x : HMap n} {g : ℕ} {S : Var}

namespace Adapter

variable (A : Adapter G x g)

/-- Points of the connected component of the Shimura datum are identified
iff related by an element of Γ. Here for the action on this domain we use
just those elements stabilizing it. -/
def level (Γ : Subgroup G) : Level A.D where
  carrier := {e | ∃ a ∈ Γ, ∀ τ, conjH a.val (A.ident τ).val = (A.ident (e τ)).val}
  one_mem' := ⟨1, Γ.one_mem, fun _ => conjH_one _⟩
  mul_mem' := by
    rintro e f ⟨a, ha, he⟩ ⟨b, hb, hf⟩
    exact ⟨_, Γ.mul_mem ha hb, fun τ => by rw [Subgroup.coe_mul, conjH_mul, hf, he]; rfl⟩
  inv_mem' := by
    rintro e ⟨a, ha, he⟩
    refine ⟨_, Γ.inv_mem ha, fun τ => ?_⟩
    obtain ⟨τ, rfl⟩ := e.surjective τ
    rw [Subgroup.coe_inv, ← he, conjH_inv_cancel, show e⁻¹ (e τ) = τ from e.left_inv τ]

theorem level_orbit {Γ : Subgroup G} (hr : Γ ≤ subpoints G ℚ) (τ z : Dom A.D) :
    (∃ e ∈ A.level Γ, e τ = z) ↔
      ∃ a ∈ Γ, conjH a.val (A.ident τ).val = (A.ident z).val := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, h⟩, rfl⟩
    exact ⟨a, ha, h τ⟩
  · rintro ⟨a, ha, h⟩
    have hb := conjH_bijOn_self a.prop ((mem_subpoints.mp (hr ha)).of_rat ℝ)
      (A.ident τ).prop (by rw [h]; exact (A.ident z).prop)
    let c := Set.BijOn.equiv _ hb
    let e := A.ident.toEquiv.trans (c.trans A.ident.symm.toEquiv)
    have he (τ) : conjH a.val (A.ident τ).val = (A.ident (e τ)).val := by
      change _ = (A.ident (A.ident.symm _)).val
      rw [Homeomorph.apply_symm_apply]
      rfl
    exact ⟨e, ⟨a, ha, he⟩, A.ident.injective (Subtype.ext ((he τ).symm.trans h))⟩

variable (u : Dom A.D → pts S)

/-- Special subvariety. -/
def Special (W : Set (pts S)) : Prop :=
  ∃ H y, Subdatum G x H y ∧ domain H y ⊆ domain G x ∧
    W = u '' {t | (A.ident t).val ∈ domain H y}

/-- Minimum dimension of a special subvariety through s. -/
def minDim (s : pts S) : ℕ :=
  (sInf {d : WithBot ℕ∞ | ∃ W, A.Special u W ∧ s ∈ W ∧ dimClosed W = d}).unbotD 0 |>.toNat

end Adapter

/-- Dimension of the MT slice (0 if point not on the slice). -/
def mtDim (τ : Mat g) : ℕ :=
  open scoped Classical in
  if h : τ ∈ loc (lieLoc (symMT τ)) then
    cdim (⟨τ,h⟩ : Dom (lieLoc (symMT τ)))
  else 0


/-- Algebraicity, dimension and minimum. -/
structure SpecialFacts (A : Adapter G x g) (u : Dom A.D → pts S) : Prop where
  algebraic (W) : A.Special u W → ∃ (Z : Var) (i : Z ⟶ S),
    IsIntegral Z.X ∧ IsClosedImmersion i.hom ∧ W = Set.range i.pt ∧
      dimClosed W = topologicalKrullDim Z.X
  least (s) : IsLeast {d : WithBot ℕ∞ | ∃ W, A.Special u W ∧ s ∈ W ∧ dimClosed W = d}
    (A.minDim u s)
  eq_mt (τ) : A.minDim u (u τ) = mtDim τ.val

/-- Topological corroboration for the component language. -/
class DomainClopen : Prop where
  clopen {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x} {g}
      (A : Adapter G x g) :
      IsClopen {y : realOrbit G x | y.val ∈ domain G x}

class LevelDatumTheory : Prop where
  good {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x} {g}
      (A : Adapter G x g) {Γ} (ha : Arithmetic Γ)
      (hf : ActionFree G x Γ) : GoodLevel A.D (A.level Γ)
  neat {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x} {g}
      (A : Adapter G x g) {Γ} (ha : Arithmetic Γ)
      (hn : Neat Γ) : ActionFree G x Γ
  special {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {x} {g}
      (A : Adapter G x g) {Γ} (ha : Arithmetic Γ)
      (hf : ActionFree G x Γ) {S : Var} {u} (hm : Model A.D (A.level Γ) S u) :
      SpecialFacts A u

end OAI.NumberTheory.Transcendence.MixedTate.Jets
