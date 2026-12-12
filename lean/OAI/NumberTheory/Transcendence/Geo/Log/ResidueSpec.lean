module

public import OAI.NumberTheory.Transcendence.Geo.Log.WeightSh
public import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
public import OAI.NumberTheory.Transcendence.Geo.Log.Stratum
public import OAI.NumberTheory.Transcendence.Geo.Log.LogHol
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Partition
public import OAI.NumberTheory.Transcendence.Geo.Topos.FiberSeq
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import Mathlib.Data.Finset.Sort

/-!
# Shape of the analytic weight residue isomorphism

Weight m projects to ordinary holomorphic forms on each closed
m-fold boundary stratum (with shift). This is a direct sum decomposition,
and on sorted wedge monomials of m algebraic Dlog generators the
coefficients are Kronecker deltas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.SnPair

open CategoryTheory AlgebraicGeometry Analytic Topology

variable {S : Scheme.{0}}

abbrev StratumIndex (X : SnPair S) (m : ℤ) := {t : Finset X.Label // (t.card : ℤ) = m}

variable (X : SnPair S) (s : S.pt ℂ) (m : ℤ)

abbrev logDiff := DiffSh.hol (X.analysis s).log

abbrev holWeight := (X.logDiff s).weight

abbrev holGr := (X.holWeight s m).subquot (X.holWeight s (m-1))

abbrev targetDiff (t : Finset X.Label) :=
  Analytic.holDiff ((X.stratum t).π.anPlot s)

abbrev ResidueTuple := ∀ t : X.StratumIndex m,
  (X.holGr s m).Arrow ((X.targetDiff s t.val).cdga.cx.shift (-m))

variable {X s m}

set_option backward.isDefEq.respectTransparency.types false in
/-- Project degree m onto its top weight. -/
def weightProj (p : X.bar.pt s) :
    ((X.logDiff s).stalk p).cdga.Piece m → (((X.holGr s m).stalk p).E m) :=
  fun x => (((X.holWeight s m).πsq (X.holWeight s (m-1))).app p).f m
    ⟨x, ((X.logDiff s).stalk p).weight_mem x.property⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Characterize the decomposition used in purity arguments. -/
structure IsResidue (u : X.ResidueTuple s m) : Prop where
  base (t : X.StratumIndex m) (q : (X.stratum t.val).pt s) :
    (u t).base q = (X.stratumMap t.val).pt q
  partition : CxSh.Arrow.Partition u
  normalized
    {t : X.StratumIndex m} {q : (X.stratum t.val).pt s} {p : X.bar.pt s} (e : (u t).base q = p)
    (r : X.StratumIndex m) (z : X.Label → X.family.total.M p.val.support)
    (hz : ∀ i ∈ r.val, (X.D i).stalk p.val.support = Ideal.span {X.family.total.α _ (z i)})
    (c : ℂ) :
    let D := (X.logDiff s).stalk p
    let a := (X.analysis s).unit.stalk p
    let E := (X.targetDiff s t.val).stalk q
    ∀ x : D.cdga.Piece m,
      x.val = D.of (algebraMap ℂ _ c) *
        ((r.val.sort (· ≤ ·)).map (fun i => D.Dlog (a.map (z i)))).prod →
      ((u t).appAt e).f m (weightProj p x) =
        Cx.shift.mk (add_neg_cancel m) (E.base (algebraMap ℂ _ (if r.val = t.val then c else 0)))

namespace IsResidue

variable {u : X.ResidueTuple s m}

lemma closed (h : IsResidue u) (t : X.StratumIndex m) :
    IsClosedEmbedding (X := (X.stratum t.val).pt s) (Y := X.bar.pt s) (u t).base := by
  rw [funext (h.base t)]
  exact (X.stratumMap t.val).isClosedEmbedding_pt _

lemma range (h : IsResidue u) (t : X.StratumIndex m) (p : X.bar.pt s) :
    p ∈ Set.range (u t).base ↔ t.val ⊆ X.active p.val.support := by
  rw [funext (h.base t)]
  exact ((X.stratumMap t.val).mem_range_analytic_pt p).trans (X.mem_range_stratumMap ..)

end IsResidue

class ResidueFacts : Prop where
  exists_isResidue {K : Type} [Field K] (X : SNC K) (s : (Sp K).pt ℂ) (m : ℤ) :
    ∃ u : X.ResidueTuple s m, IsResidue u

end OAI.NumberTheory.Transcendence.SnPair

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry

variable {S : Scheme.{0}} {A : LogFam (.units S)}
variable {ι : Type} {D : ι → A.X.IdealSheafData}

/-- Existence of label generators, as in the Boundary file but without
the internal predicate `Generates`. -/
lemma Boundary.exists_generator (h : A.Boundary D) (x : A.X) (i : ι) :
    ∃ m : A.total.M x, (D i).stalk x = Ideal.span {A.total.α x m} := by
  induction h using Boundary.inductionOn with | case _ _ s =>
    exact LogSch.exists_generator (s.sncAt x) i

lemma Boundary.exists_eqα (h : A.Boundary D)
    {x : A.X} {i : ι} {a : A.X.Os x} (e : (D i).stalk x = Ideal.span {a}) :
    ∃ m : A.total.M x, A.total.α x m = a := by
  obtain ⟨m, hm⟩ := h.exists_generator x i
  obtain ⟨u, hu⟩ := LogSch.associated_of_span_local (Eq.trans (Eq.symm hm) e)
  exact ⟨m * (A.total.isLog x).unit u, by rw [map_mul, Prelog.IsLog.α_unit]; exact hu⟩

end OAI.NumberTheory.Transcendence.LogFam
