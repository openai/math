module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light.Motion
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Returns
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Descent.Elements
import OAI.NumberTheory.Langlands.Param.Semisimple
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.Chevalley

/-!
# Recognize the shared parameter on the tape

Supply tape coefficient evidence cofinitely to identify the shared parameter
(its localizations are read by the coefficient). Then read at a specific prime.
Also supply the pairing identity for Satake matches.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open FRep _root_.Filter GlobalLanglandsGroup WeilDegree
open scoped Topology ComplexConjugate

private theorem trivial_of_char {G : Type} [Group G] [TopologicalSpace G] (P : Param G)
    (S : Subgroup G) [S.Normal] (h : ∀ x ∈ S, P.char x = P.char 1) :
    P.TrivialOn S := by
  have e : (P.rep.comp S.subtype).Iso (FRep.trivial ℂ S P.rep.V) := by
    rw [(P.semisimple_rep.res_normal S).iso_iff_char_eq (semisimple_trivial ..)]
    funext x
    calc
      _ = P.rep.char x.val := rfl
      _ = P.rep.char 1 := by rw [P.char_rep, h x.val x.property]
      _ = _ := by rw [char, map_one]; rfl
  obtain ⟨i⟩ := e
  intro x hx
  have := i.symm.conj_apply_self ⟨x, hx⟩
  change i.symm.toLinearEquiv.conjAlgEquiv ℂ 1 = P.rep.ρ x at this
  rw [map_one] at this
  exact this.symm

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ} {a : ℤ} {X : FRep (QpBar ℓ) (AbsGal ℚ)}

open Descent PNT

variable {L : Type} [Group L] [TopologicalSpace L] [GalCompact L] [HasLoc L]
  {e : ClosureHom ℚ ℚ} {s : Signal} {D : Set (FinPlace ℚ)}
  {t : MatrixTape K} [Stabilizers K] [LocPlaced K] [LocCompatible K]

lemma Remembers.read {P : Param (ZF L e)} (r : Remembers t a X.dim P)
    {v : FinPlace ℚ} (hf : Feeds ι a X D s)
    (hv : v.p ∈ s.good) (h : t.Plays s v) : ReadAt ι X P v := by
  constructor
  · apply trivial_of_char
    intro x hx
    change P.char (locFin L e v x) = P.char (locFin L e v 1)
    have de : deg x.1 = 0 := (mem_inertia _).mp hx.1
    rw [r.local_power hf hv h x, r.local_power hf hv h 1, de]
    simp
  · intro n
    rw [gFrob, aFrob, ← map_inv, ← map_pow, r.local_power hf hv h, v.gFrob_eq]
    simp

variable [Transfer K L] [LocSM1 K] [LocSmoothSM1 K] [SatakeAPI L]
    [PeriodRings] [GeoAPI] [IdealTheorem] [FrobeniusDensity] [ClearPNT] [LAG.SimpleEigenAPI]

variable (L e) in
theorem prepare (solo : Solo X) (c : Clear ι a X)
    (hf : Feeds ι a X D s)
    (h : ∀ᶠ v in cofinite, v.p ∈ s.good ∧ t.Plays s v) :
    let P := aut L e ι X
    P.Simple ∧ Satake ι X P ∧ Remembers t a X.dim P := by
  obtain ⟨P, simple, r⟩ := supply_motion (L := L) (e' := e) solo c hf h
  have sat : Satake ι X P := by
    filter_upwards [h] with v hv using (r.read hf hv.1 hv.2).matchAt.2
  rw [sat.aut_eq]
  exact ⟨simple, sat, r⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light

open Selection GlobalLanglandsGroup FRep

variable [PeriodRings] [GeoAPI] [PNT.IdealTheorem] [ClearPNT]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [LocSmoothSM1 K] [SatakeAPI K]
  {e : ClosureHom ℚ ℚ} {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}

lemma matching_pair (w : ℤ) : PairLaw K e ι w := by
  intro X Y P Q hy hx
  have cx : Clear ι (-w) X := ⟨hx.geom, hx.ss, by simpa using hx.wt⟩
  have cy : Clear ι (-w) Y := ⟨hy.geom, hy.ss, by simpa using hy.wt⟩
  have sat := hy.sat.dual.tensor hx.sat
  have u : (Q.dual * P).Unitary := by
    rw [← Param.hasWeight_zero, sat.hasWeight_iff]
    simpa using (cy.dual.tensor cx).weight
  obtain ⟨r, eq⟩ := (Param.unitary_iff_exists _).mp u
  have h := tally cy cx (fun _ : Unit => r) (fun _ => 1) (by
    filter_upwards [sat.trace_arithmetic] with v hv
    simp [note, ← r.char_toParam, eq, hv, aFrobTrace])
  have iso : r.rep.Iso (Q.rep.dual.tensor P.rep) :=
    r.rep_toParam.symm.trans (by
      rw [eq]
      exact (Param.rep_mul_of_semisimple _ _
        ((Param.semisimple_rep _).tensor (Param.semisimple_rep _))).trans
        (Q.rep_dual.tensor (.refl _)))
  have eqd : URep.Class.homDim 1 r = Q.homDim P :=
    (((URep.Class.rep_iso _).symm.trans URep.Class.rep_one).homDim
      (r.rep_iso.symm.trans iso)).trans (homDim_eq_invariant ..).symm
  simpa [eqd] using h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Light
