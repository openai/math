module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FiberRank
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyTruncation
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Geo.Log.VB
public import OAI.NumberTheory.Transcendence.Geo.Along.RBC
public import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact

/-!
# Cohomology and base change for smooth projective families

Derived base change descends to ordinary cohomology by induction using
flatness. The same induction checks the Hodge truncations after identifying
their ranks with the ranks of the fiber filtrations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyBaseChange

open AlgebraicGeometry CategoryTheory Cell Geo LogFam DiffSpace

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

variable {A R : Type} [CommRing A] [CommRing R] {T : Theory}

abbrev H (T : Theory) (X : Cell (SchFT A)) (i : ℤ) :=
  (X.coh (naive T A)).H i

def pullT (T : Theory) {σ : A →+* R}
    {X : Cell (SchFT A)} {Y : Cell (SchFT R)}
    (f : Along Y X (Sp.map σ)) (i : ℤ) : H T X i →ₛₗ[σ] H T Y i :=
  (f.pull (naiveBase T σ)).HSemilinear (f.pull_semilinear (naiveBase_semi T σ)) i

def inc (p : ℤ) (X : Cell (SchFT A)) (i : ℤ) :
    H (derivedF p) X i →ₗ[A] X.HN i :=
  (X.cohNat (Ninc A p)).HLinear (cohNat_linear (naiveMap_linear _)) i

attribute [local irreducible] derived derivedF incF Cell.coh Cx.Hom.H

lemma inc_pullT (p : ℤ) {σ : A →+* R} {X : Cell (SchFT A)} {Y : Cell (SchFT R)}
    (f : Along Y X (Sp.map σ)) (i y) :
    inc p Y i (pullT (derivedF p) f i y) = f.pullN i (inc p X i y) :=
  Cx.square_H_apply
    (f.pull_square (naiveBase (derivedF p) σ) (Nbase σ) (Ninc A p) (Ninc R p)
      (fun Z => congrArg (fun u => Cx.NatX.app u (.op Z)) (naiveMap_base (incF p) σ).symm)) y

def BC (T : Theory) (X : Cell (SchFT A)) (i : ℤ) : Prop :=
  ∀ ⦃R : Type⦄ [CommRing R] {σ : A →+* R} {Y : Cell (SchFT R)}
    (f : Along Y X (Sp.map σ)), f.IsCart → IsBC σ (pullT T f i)

section
variable [EvalFacts] {X : Cell (SchFT A)}

lemma fin [IsNoetherianRing A] (t : IsDR T) (h : SmoothProjectiveCell X) :
    (X.coh (naive T A)).IsHFinite A :=
  X.isHFinite_coh _ (fun j => EvalFacts.ofSFT_finite t _ (h.projective j))

lemma bc_step (t : IsDR T) (h : SmoothProjectiveCell X) (i : ℤ)
    (fl : ∀ j, i < j → Module.Flat A (H T X j)) : BC T X i := by
  intro R _ σ Y f c
  refine (c.rbc_pull (naiveBase T σ) (fun j => EvalFacts.ofSFT_rbc t _ _ (.inr ?_))).isBC i (.inr fl)
  have := h.smooth j
  exact ⟨inferInstanceAs (Flat (X.X j).π), vb_of_strict _ (LogSch.unitsMap_strict _) this⟩

end

/-! ## Fibers -/

variable {ι : Type} {B : RationalPrincipalOpen ι} {X : Cell (SchFT B.R)}

local notation "idc" => RingHom.id ℂ
abbrev fiber (X : Cell (SchFT B.R)) (x : B.domain) := CohomologyFiber.cell X (B.toPoint x)

lemma BC.fiber {i} (b : BC T X i) (x : B.domain) :
    IsBC (B.evaluate x) (pullT T (X.bc (Sp.map (B.evaluate x))) i) :=
  b _ (X.isCart_bc _)

section
variable [HodgeComparison]

/-- Period identification on the geometric fiber. -/
def read (h : SmoothProjectiveCell X) (x : B.domain) (i) :
    (fiber X x).HN i ≃ₗ[ℂ] X.HB (B.toPoint x) ℂ i :=
  let Y := fiber X x
  (LinearEquiv.ofBijective ((Y.period idc i).comp (Y.fromN i))
    (((IsBC.iff_bijective_id _).mp (Y.isBC_period idc i)).comp
      (Y.fromN_bijective idc (h.baseChange _).smooth i))).trans
    (CohomologyFiber.bch X _ i ℂ).symm

lemma read_pull (h : SmoothProjectiveCell X) (x : B.domain) (i y) :
    read h x i ((X.bc (Sp.map (B.evaluate x))).pullN i y) = X.periodN (B.evaluate x) i y := rfl

lemma read_F (h : SmoothProjectiveCell X) (x : B.domain) (i p y) :
    read h x i y ∈ CohomologyFiber.F X (B.toPoint x) i p ↔ y ∈ (inc p (fiber X x) i).range := by
  let Y := fiber X x
  change CohomologyFiber.bch X _ i ℂ ((CohomologyFiber.bch X _ i ℂ).symm
    (Y.period idc i (Y.fromN i y))) ∈ Y.F _ _ _ ↔ _
  rw [LinearEquiv.apply_symm_apply, period_mem_F_iff,
    ((h.baseChange _).naive_truncation i p).2]
  exact exists_congr fun _ => (Y.fromN_bijective idc (h.baseChange _).smooth i).injective.eq_iff

lemma BC.per {i} (b : BC derived X i) (h : SmoothProjectiveCell X) (x : B.domain) :
    IsBC (B.evaluate x) (X.periodN (B.evaluate x) i) :=
  ((IsBC.iff_bijective_id (read h x i).toLinearMap).mpr (read h x i).bijective).comp
    (b.fiber x)

end

/-! ## Induction -/

open FiberRank
variable [Fintype ι]

lemma finite [EvalFacts] (t : IsDR T) (h : SmoothProjectiveCell X) (i) :
    Module.Finite B.R (H T X i) :=
  have := Algebra.FiniteType.isNoetherianRing ℚ B.R
  (fin t h).finite i

private lemma induction_step [EvalFacts] (t : IsDR T) (h : SmoothProjectiveCell X)
    (step : ∀ i, BC T X i → Uniform B (H T X i)) (i : ℤ) :
    BC T X i ∧ Uniform B (H T X i) := by
  have := Algebra.FiniteType.isNoetherianRing ℚ B.R
  obtain ⟨m,hm⟩ := (fin t h).above
  have fl (j) : Module.Flat B.R (H T X j) := by
    induction j using WellFounded.induction (measure fun j => (m + 1 - j).toNat).wf with
    | h j ih =>
      by_cases e : m < j
      · have : Subsingleton (H T X j) := hm j e
        infer_instance
      have := finite t h j
      refine (step j (bc_step t h j ?_)).flat
      intro k hk
      exact ih _ (show (m+1-k).toNat < (m+1-j).toNat by omega)
  have b := bc_step t h i (fun j _ => fl j)
  exact ⟨b,step i b⟩

variable [EvalFacts] [HodgeComparison]

lemma full (h : SmoothProjectiveCell X) (i) :
    BC derived X i ∧ Uniform B (X.HN i) := by
  refine induction_step .all h ?_ i
  intro j b x y
  rw [dimension_of_isBaseChange (b.per h x), dimension_of_isBaseChange (b.per h y)]
  let fam : CohomologyFamily B := ⟨X,j,h⟩
  exact (fam.transport ℂ (.mk (PathConnectedSpace.somePath x y))).finrank_eq

omit [Fintype ι] [EvalFacts] in
lemma F_test (h : SmoothProjectiveCell X) (p i : ℤ) (b : BC (derivedF p) X i) (x : B.domain) :
    (inc p X i).range.spanMap (X.periodN (B.evaluate x) i) = CohomologyFiber.F X (B.toPoint x) i p ∧
    Module.finrank ℂ (CohomologyFiber.F X (B.toPoint x) i p) = dimension (H (derivedF p) X i) x := by
  let Y := fiber X x
  let e := read h x i
  let j := e.toLinearMap.comp (inc p Y i)
  have r : CohomologyFiber.F X (B.toPoint x) i p = j.range := by
    ext y
    obtain ⟨v,rfl⟩ := e.surjective y
    exact (read_F h x i p v).trans (exists_congr fun _ => e.injective.eq_iff.symm)
  rw [r]
  constructor
  · exact span_range (b.fiber x) _ _ j fun _ => congrArg e (inc_pullT ..)
  · rw [dimension_of_isBaseChange (b.fiber x)]
    exact (LinearEquiv.ofInjective j
      (e.injective.comp ((h.baseChange _).naive_truncation i p).1)).finrank_eq.symm

lemma cut (h : SmoothProjectiveCell X) (p i : ℤ) :
    BC (derivedF p) X i ∧ Uniform B (H (derivedF p) X i) := by
  refine induction_step (.cut p) h ?_ i
  intro j b
  have : Module.Finite B.R (X.HN j) := finite .all h j
  have := finite (.cut p) h j
  obtain ⟨d,u⟩ := full h j
  have atx (x : B.domain) :
      dimension (X.HN j ⧸ (inc p X j).range) x + dimension (H (derivedF p) X j) x =
        dimension (X.HN j) x := by
    have := (d.per h x).finite
    obtain ⟨s,t⟩ := F_test h p j b x
    rw [← t, ← s]
    exact fundamental (d.per h x) _
  exact (uniform_pair (fun x y => ((atx x).trans (u x y)).trans (atx y).symm)).2

end OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyBaseChange
