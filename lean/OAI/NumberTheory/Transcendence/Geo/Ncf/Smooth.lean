module

public import OAI.NumberTheory.Transcendence.Geo.Ncf.SiteFacts

import OAI.NumberTheory.Transcendence.Geo.Ncf.Flat
import OAI.NumberTheory.Transcendence.Deep.Frob.Ncf
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
import OAI.NumberTheory.Transcendence.Geo.QC.Finite

/-!
# Smoothness facts for a normal crossings family over a polynomial ring

The form `dt/d` spans base log 1-forms, and pulls back to a nowhere
vanishing form on the total space. Both the absolute and relative
log 1-forms are vector bundles.
-/

open CategoryTheory AlgebraicGeometry Polynomial Module
open OAI.NumberTheory.Transcendence LogSch LogFam

noncomputable section

variable {R : Type} [CommRing R] {d : R[X]}

local notation "P" => polyProjection d
local notation "W" => polyForm d

namespace AlgebraicGeometry.NcfBase

variable (h : NcfBase (Sp.map C) (polyIdeal d)) (hd : d.Separable) (x : Sp R[X])

include h

private lemma coord : (P).HasCoord := hasCoord_ofDivisors _ h.snc

include hd

private lemma basis :
    ∃ b : Basis Unit ((Sp R[X]).Os x) ((P).family.diff.stalk x).Omega,
      ∃ a : (Sp R[X]).Os x, a • W x () = b () := by
  have c := h.coord.cancel x
  by_cases hx : x ∈ (polyIdeal d).support
  · have l := h.logCoord hx (t := polyLog d x ())
      (spLabels_stalk (fun _ : Unit => d) () x)
    refine ⟨l.basis c, spScalars _ (derivative d) x (), ?_⟩
    refine Eq.trans ?_ (l.basis_apply c ()).symm
    exact congrArg (fun v => v x ()) (polyForm_dlog d hd)
  · have st : ((P).stalkMap x).log.IsStrict := .of_trivial _
      (fun t => (trivialAt_units _ _ t).map _) (trivialAt_ofOne hx)
    have l := PLRing.Hom.IsCoord.of_strict.{0} st (Sp.chart_polynomial x).nilCoord
    refine ⟨l.basis c, spScalars _ d x (), ?_⟩
    refine Eq.trans ?_ (l.basis_apply c ()).symm
    refine (hasDeriv_X d hd x).symm.trans ?_
    rw [spScalars_apply]
    rfl

public lemma span_polyForm (v : ((P).family.diff.stalk x).Omega) :
    ∃ a : (Sp R[X]).Os x, a • W x () = v := by
  obtain ⟨b,a,e⟩ := h.basis hd x
  refine ⟨b.repr v () * a, ?_⟩
  rw [mul_smul, e]
  simpa using b.sum_repr v

public lemma dual_polyForm :
    ∃ l : ((P).family.diff.stalk x).Omega →ₗ[(Sp R[X]).Os x] (Sp R[X]).Os x,
      l (W x ()) = 1 := by
  obtain ⟨b,a,e⟩ := h.basis hd x
  refine ⟨a • b.coord (), ?_⟩
  rw [LinearMap.smul_apply, ← map_smul, e]
  simp

end AlgebraicGeometry.NcfBase

namespace OAI.NumberTheory.Transcendence.LogFam

variable {S T : LogSch} (A : LogFam S) (p : S ⟶ T) (w : p.OneForm)

private lemma coord_unimodular (ha : A.π.HasCoord) (hp : p.HasCoord)
    (h : ∀ x, ∃ l : (p.family.diff.stalk x).Omega →ₗ[S.X.Os x] S.X.Os x,
      l (w x ()) = 1) :
    A.Unimodular p w :=
  fun x => (ha.stalk x).lift_value (hp.stalk _) (Hom.comp_stalkMap A.π p x)
    (hp.cancel _) (ha.cancel x) (A.allows_base p x) (x := w _ ()) (h _)

private lemma coord_vb [IsLocallyNoetherian A.X] (ha : A.π.HasCoord)
    (v : (A.absDiff p).omega.VB)
    (span : ∀ x y, ∃ a : S.X.Os x, a • w x () = y) :
    A.diff.omega.VB := by
  let f : A.X.𝒪.self.Hom (A.absDiff p).omega :=
    { stalk x := LinearMap.toSpanSingleton _ _ (A.baseForm p w x ())
      good := fun _ _ h => (A.absDiff p).omega.good_smul h
        ((A.baseForm p w).isGlobal _) }
  let g := (A.allows_rel p).omegaMap.toId
  have s x : Function.Surjective (g x) := (A.tower p x).surjective
  have fp : A.diff.omega.FP := ModSh.fp_iff_qc_ft.mpr
    ⟨.of_right_exact f g (fun x => (A.tower p x).line (w _ ()) (span _))
      s A.X.𝒪.vb_self.qc v.qc,
     v.ft.of_surjective g s⟩
  intro x
  obtain ⟨_,_,_,c⟩ := ha.stalk x
  exact (fp x).vbAt_of_free (Module.Free.of_basis (c.basis (ha.cancel x)))

end OAI.NumberTheory.Transcendence.LogFam

namespace AlgebraicGeometry.Ncf

variable {ι : Type} [Fintype ι] {m : ι → ℕ} {Y : Scheme.{0}}
    {f : Y ⟶ Sp R[X]} {V : ι → Y.IdealSheafData}
    (h : Ncf (Sp.map C) (polyIdeal d) m f V) (hd : d.Separable)

local notation "A" => h.logFam

public lemma abs_vb : ((A).absDiff P).omega.VB :=
  vb_ofDivisors (h.log ≫ P) h.snc

include hd

public lemma unimodular_poly : (A).Unimodular P W :=
  (A).coord_unimodular P W h.hasCoord h.shape.base.coord (h.shape.base.dual_polyForm hd)

public lemma flat_poly [IsNoetherianRing R] : (A).FlatFamily := by
  have := h.snc.smooth
  have : IsLocallyNoetherian (A).X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ Sp.map C)
  exact ⟨h.flat, (A).coord_vb P W h.hasCoord h.abs_vb (h.shape.base.span_polyForm hd)⟩

end AlgebraicGeometry.Ncf
