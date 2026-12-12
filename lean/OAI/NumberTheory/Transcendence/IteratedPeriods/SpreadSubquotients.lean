module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Split subquotients of spread comparison systems

Both the injective and surjective arrows in a split presentation
preserve the differential equations and the mixed Hodge structures.
They realize the weight and Hodge filtrations on each fiber.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread.System

open Matrix Function
open Groups

variable {W : MarkedSpread}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Two conditions for interpreting systems and arrows. Not by
itself geometricity. -/
structure IsHorizontalHodgeSystem (S : W.System n) : Prop where
  horizontal : IsHorizontalOnDisks W.pointAt (fun t => (S.fiber t).P.val) S.connection
  mhs (t) : (S.fiber t).IsMHS id

/-- Morphism (here just in Betti, de Rham realizations; preserving
connection and mixed Hodge structures). -/
structure IsComparisonMorphism (R : W.System n) (S : W.System m) (b : Matrix m n ℂ)
    (d : Matrix m n W.A) : Prop where
  hom (t) : (R.fiber t).IsHom (S.fiber t) b
  dR (t) : (R.fiber t).dR (S.fiber t) b = d.map (W.pointAt t)
  connection (i j) :
    KaehlerDifferential.D W.E W.A (d i j) + ∑ k, d k j • S.connection i k =
      ∑ k, d i k • R.connection k j

/-- A subsystem. -/
def Embeds (R : W.System n) (S : W.System m) : Prop :=
  ∃ b d, R.IsComparisonMorphism S b d ∧ Injective b.mulVec ∧ ∃ d' : Matrix n m W.A, d' * d = 1

/-- Having a quotient. -/
def Projects (R : W.System n) (S : W.System m) : Prop :=
  ∃ b d, R.IsComparisonMorphism S b d ∧ Surjective b.mulVec ∧ ∃ d' : Matrix n m W.A, d * d' = 1

/-- A split presentation as subquotient (requiring validity along the way). -/
structure IsSplitSubquotient (R : W.System n) (S : W.System m) : Prop where
  valid : R.IsHorizontalHodgeSystem
  ambient : S.IsHorizontalHodgeSystem
  span : ∃ (p : Type) (_ : DecidableEq p) (_ : Fintype p) (T : W.System p),
    T.IsHorizontalHodgeSystem ∧ T.Embeds S ∧ T.Projects R

/-- Tate twisting. -/
def tateTwist (R : W.System n) (a : ℤ) : W.System n where
  fiber t := (R.fiber t).tateTwist (archTate ⊤) a
  connection := R.connection

variable {R : W.System n} {S : W.System m} {b : Matrix m n ℂ} {d : Matrix m n W.A}

lemma IsComparisonMorphism.rational (h : R.IsComparisonMorphism S b d) : IsRationalPoint ℚ b :=
  (h.hom W.origin).rat

lemma IsComparisonMorphism.comm (h : R.IsComparisonMorphism S b d) (t : W.Cover) :
    (S.fiber t).P.val * b = d.map (W.pointAt t) * (R.fiber t).P.val := by
  rw [← h.dR t]
  exact ((R.fiber t).dR_comm _ _).symm

lemma IsSplitSubquotient.subquotient (h : R.IsSplitSubquotient S) (t : W.Cover) :
    (R.fiber t).Subquotient (S.fiber t) := by
  obtain ⟨p, _, _, T, _, ⟨_, _, i, hi, _⟩, _, _, q, hq, _⟩ := h.span
  exact .of_mono_epi (i.hom t) hi (q.hom t) hq

theorem IsComparisonMorphism.one (R : W.System n) : R.IsComparisonMorphism R 1 1 where
  hom t := (R.fiber t).isHom_id
  dR t := by ext; simp [one_apply, apply_ite]
  connection i j := by
    have hz (i j) : (0 : W.A) • R.connection i j = 0 := Module.zero_smul (R := W.A) (R.connection i j)
    simp [one_apply, apply_ite, ite_smul, hz]

theorem Embeds.refl (R : W.System n) : R.Embeds R :=
  ⟨_, _, .one _, minj_one, 1, one_mul _⟩

theorem Projects.refl (R : W.System n) : R.Projects R :=
  ⟨_, _, .one _, msurj_one, 1, mul_one _⟩

theorem IsSplitSubquotient.refl (h : R.IsHorizontalHodgeSystem) : R.IsSplitSubquotient R :=
  ⟨h, h, _, inferInstance, inferInstance, R, h, .refl _, .refl _⟩

lemma twist_P (R : W.System n) (a : ℤ) (t : W.Cover) :
    ((R.tateTwist a).fiber t).P.val = ((tatePeriodUnit ^ a).val : ℂ) • (R.fiber t).P.val := by
  simp only [tateTwist, RSys.tateTwist_P, gl1_archTate_P]
  rfl

theorem IsHorizontalHodgeSystem.twist {R : W.System n} (h : R.IsHorizontalHodgeSystem) (a : ℤ) : (R.tateTwist a).IsHorizontalHodgeSystem where
  horizontal γ g c e i j := by
    simp only [twist_P, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_neg]
    exact (h.horizontal γ g c e i j).const_mul _
  mhs t := (h.mhs t).tateTwist (archTate_tateAction _) a

/-!
## Reading a subquotient span

For the two `IsComparisonMorphism`s in `IsSplitSubquotient.span`, the Betti matrices i (injective)
and q (surjective) exhibit the subspaces

    D₀ = i(ker q)    ≤    D₁ = im i.

Here we check that they are rational, stable for all fiber
Mumford–Tate groups in the marking. In particular this includes
the generic group (taken at a very general point).
We also read off the induced filtrations.
-/

def Invariant (S : W.System m) (D : Submodule ℂ (m → ℂ)) : Prop :=
  DefinedOver ℚ (SetLike.coe D) ∧
    ∀ t, ∀ g ∈ (S.fiber t).mt id, MatStable g.val D

lemma invariant {D : Submodule ℂ (m → ℂ)}
    (h : ∀ t, (S.fiber t).IsSub D) : S.Invariant D :=
  ⟨(h W.origin).defined, fun t _ hg => (h t).stable_group ((S.fiber t).mt_le_group id hg)⟩

variable {p : Type} [DecidableEq p] [Fintype p] {T : W.System p}
  {i : Matrix m p ℂ} {q : Matrix n p ℂ} {j : Matrix m p W.A} {k : Matrix n p W.A}

theorem IsComparisonMorphism.invariants (a : T.IsComparisonMorphism S i j) (c : T.IsComparisonMorphism R q k) :
    S.Invariant i.mulVecLin.range ∧
    S.Invariant (q.mulVecLin.ker.map i.mulVecLin) :=
  ⟨invariant (fun t => (a.hom t).range),
   invariant (fun t => (c.hom t).ker.map (a.hom t))⟩

theorem IsComparisonMorphism.filtrations (a : T.IsComparisonMorphism S i j) (c : T.IsComparisonMorphism R q k)
    (hi : Injective i.mulVec) (hq : Surjective q.mulVec) (hT : T.IsHorizontalHodgeSystem)
    (t : W.Cover) (w : ℤ) :
    (R.fiber t).W id w = (((S.fiber t).W id w).comap i.mulVecLin).map q.mulVecLin ∧
    (R.fiber t).F id w = (((S.fiber t).F id w).comap i.mulVecLin).map q.mulVecLin := by
  have e := (hT.mhs t).exhausts
  constructor
  · rw [(a.hom t).comap_W_of_mono e hi, (c.hom t).map_W_of_epi e hq]
  · rw [(a.hom t).comap_F_of_mono e hi, (c.hom t).map_F_of_epi e hq]

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread.System

end

/-! ## Collections of comparison systems -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

/-- Predicate on systems. -/
abbrev ChartCollection :=
  ∀ ⦃W : MarkedSpread⦄ ⦃n : Type⦄ [DecidableEq n] [Fintype n], W.System n → Prop

namespace ChartCollection

/-- Closure of a collection under Tate twists. -/
def twists (B : ChartCollection) : ChartCollection := fun {W} {n} _ _ S =>
  ∃ (R : W.System n) (a : ℤ), B R ∧ R.tateTwist a = S

/-- Closure under split subquotients of Tate twists. -/
def certified (B : ChartCollection) : ChartCollection := fun {W} {_} _ _ R =>
  ∃ (m : Type) (_ : DecidableEq m) (_ : Fintype m) (S : W.System m),
    B.twists S ∧ R.IsSplitSubquotient S

theorem twists_mono : Monotone twists := by
  rintro B C h _ _ _ _ _ ⟨R, a, hR, e⟩
  exact ⟨R, a, h _ _ _ _ _ hR, e⟩

theorem certified_mono : Monotone certified := by
  rintro B C h _ _ _ _ _ ⟨_, _, _, S, hS, e⟩
  exact ⟨_, inferInstance, inferInstance, S, twists_mono h _ _ _ _ _ hS, e⟩

end ChartCollection

end OAI.NumberTheory.Transcendence.IteratedPeriods
