module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Returns
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ProjectionOps
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GrunwaldAPI

import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Elements
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Decode
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Launch

We have readings for inductions marked by finite characters. We want
to pass to an induction with an arbitrary Artin twist. We use
approximation to pick a parameter at field level, then decoding on one
marker at a time to certify the induction.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Descent

open ArithmeticGeometry.Langlands
open GlobalLanglandsGroup Selection _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] [PeriodRings]

/-- Projected candidate equals the known match, in a simple case.
Note how pairing with the occurrence witness rules out a remainder. -/
private lemma recognize
    {r : ClosureHom ℚ ℚ} {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {w : ℤ}
    {X : FRep (QpBar p) (AbsGal ℚ)} {P Q : Param (ZF K r)}
    (pair : PairLaw K r ι w)
    (h : Projected ι w X P) (hx : X.Simple) (hq : Q.Simple) (hs : Satake ι X Q) :
    P = Q := by
  have ht : Test ι w X Q := ⟨h.toGood, hs⟩
  have hle : Q ≤ P := hq.le_iff.mpr ((h.pairing ht).symm ▸ hx.homDim_self_pos)
  obtain ⟨D, rfl⟩ := exists_add_of_le hle
  obtain ⟨_, R, hR, hle⟩ := h.occurs
  have he : R.homDim Q + R.homDim D = R.homDim Q := by
    rw [← Param.homDim_add_right, h.pairing hR, pair hR ht]
  suffices D = 0 by rw [this, add_zero]
  by_contra hn
  have : 0 < R.homDim D :=
    (D.homDim_self_pos_iff.mpr hn).trans_le
      (D.homDim_mono D (le_add_self.trans hle) le_rfl)
  omega

variable (K) [SatakeAPI K] [AdjAPI K] [LocMackey K] [LocCompatible K]
  [GrunwaldAPI] [GeoAPI] [GeoWeightPurity] [IndGeomAPI] [IndFrobAPI] [MarkerAPI]
  [ArtGeo] [TensorSS]

theorem returns_of_inputs : Returns K := by
  constructor
  intro F _ _ e r a p _ ι pair X hx hg s hs T W ht htg hw hi hv marks

  -- Projection (using all markers)
  obtain ⟨w, wt⟩ := htg.simple_weight ht ι
  obtain ⟨P, -, hp⟩ := descends a (PairLaw.transport (pair 0) a)
    ⟨ht.semisimple, htg, wt⟩ ht
    (fun Y hd ho hy => ⟨_, hy, (marks Y hd ho).2.2.1⟩)

  let Q := (P * aut K e ι W).ind a.map
  let ok (v : FinPlace ℚ) := v.UnramOf a.f.base ∧
    ∀ u, u.restrict a.f.base = v → T.Good u ∧ W.Good u

  -- Match any finite challenge from readings of one marker
  have read (t : Set (FinPlace ℚ)) (hf : t.Finite) (ht : ∀ v ∈ t, ok v) :
      ∃ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 ∧ Y.OpenKer ∧
        let Z := (T.tensor Y).galInd a.f
        (∀ v ∈ t, Z.Good v) ∧
          ∀ v ∈ t, ReadAt ι Z (aut K r ι Z) v → MatchAt ι X Q v := by
    obtain ⟨Y, hd, ho, good, play⟩ := decode_full a ι T P W hw t hf
      (fun v h => (ht v h).1)
      (fun u h => ((ht _ h).2 u rfl).1)
      (fun u h => ((ht _ h).2 u rfl).2)
    obtain ⟨hz, hq, hsat, -⟩ := marks Y hd ho
    rw [recognize (pair w) (hp.mark a hd ho) hz hq hsat] at play
    exact ⟨Y, hd, ho, good, fun v h hm => (play v h hm).of_iso hi⟩

  -- In particular, get Satake by singleton challenges outside s
  have he : ∀ᶠ v in cofinite, ok v :=
    (FinPlace.almost_every_unram a.f.base).and ((FRep.eventually_over a.f.base _).mpr
      (htg.eventually_good.and (ArtGeo.geometric hw).eventually_good))
  have hne : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  have hsat : Satake ι X Q := by
    filter_upwards [he, hne] with v h hn
    obtain ⟨Y, hd, ho, good, play⟩ := read {v} (Set.finite_singleton v) (by simpa)
    exact (play v rfl ((marks Y hd ho).2.2.2 v hn (good v rfl))).2

  obtain ⟨w', wx⟩ := hg.simple_weight hx ι
  have hq : Test ι w' X Q := ⟨⟨hx.semisimple, hg, wx⟩, hsat⟩
  rw [hsat.aut_eq]
  refine ⟨Param.simple_iff_homDim.mpr ?_, hsat, read s hs hv⟩
  exact (pair w' hq hq).trans hx.homDim_self

end OAI.NumberTheory.Langlands.GaloisReciprocity.Descent
