module

public import OAI.NumberTheory.Transcendence.Geo.Ncf.Strict
public import OAI.NumberTheory.Transcendence.Geo.Log.SNCBundle
public import OAI.NumberTheory.Transcendence.Deep.Frob.Model
public import OAI.NumberTheory.Transcendence.Deep.Frob.LiftExchange

/-!
# Coordinates for a normal crossings family

Application of log-coordinate exchange at a puncture. A local
parameter on the curve pulls back to a monomial in vertical labels
times a unit. Its log differential has unit coefficient modulo
the maximal ideal, at any active label, because multiplicities are
assumed invertible. Thus it can replace that label among log lift
coordinates, giving relative coordinates over the curve.
-/

public section
noncomputable section

open CategoryTheory
open OAI.NumberTheory.Transcendence LogSch PLRing Deep.Crys

namespace AlgebraicGeometry

variable {T S X : Scheme.{0}} {s : S ⟶ T} {D : S.IdealSheafData}

open Scheme.Hom Scheme.IdealSheafData

lemma NcfBase.logCoord (h : NcfBase s D)
    {x : S} (hx : x ∈ D.support) {t : (ofOne D).M x}
    (ht : D.stalk x = Ideal.span {(ofOne D).α x t}) :
    Hom.IsCoord.{0} ((toUnits (ofOne D) s).stalkMap x) (fun _ : Unit => .inr t) := by
  let z : Unit → (ofOne D).M x := fun _ => t
  let y : Empty → S.Os x := fun _ => (ofOne D).α x t
  have hn := h.snc.sncAt x
  let e : Unit ≃ active x (fun _ : Unit => D) :=
    ⟨fun i => ⟨i, hx⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  have c : s.Coord x ((ofOne D).α x ∘ z) :=
    (hn.coord_of_gens (t := fun _ => (ofOne D).α x t) (fun _ => ht)).reindex e
  let r : Unit ⊕ Empty ≃ Unit := Equiv.sumEmpty ..
  have ct : s.Chart x (Sum.elim ((ofOne D).α x ∘ z) y) := by
    convert (c.chart (by simp [h.rdim])).reindex r using 1
    funext i
    cases i with
    | inl => rfl
    | inr j => cases j
  exact ((toUnits (ofOne D) s).isCoord_free (trivialAt_units _ _)
    (free_all hn z (fun _ => ht)) ct).reindex r.symm

namespace Ncf
variable {ι : Type} [Fintype ι] {f : X ⟶ S} {m : ι → ℕ} {V : ι → X.IdealSheafData}
    (h : Ncf s D m f V)

section Active
variable {x : X} (i : active x V)
  (z : active x V → (ofDivisors V).M x)
  (hz : ∀ i : active x V, (V i).stalk x = Ideal.span {(ofDivisors V).α x (z i)})

include hz
omit [Fintype ι] in
lemma not_isUnit : ¬ IsUnit ((ofDivisors V).α x (z i)) := by
  rw [← Ideal.span_singleton_eq_top, ← hz, ← ne_eq, ← mem_support_iff_stalk_ne_top]
  exact i.2

lemma multiplicity_log {t : (ofOne D).M (f x)}
    (ht : D.stalk (f x) = Ideal.span {(ofOne D).α (f x) t}) :
    multiplicity (z i) (h.log.map x t) = m i := by
  classical
  let : Fintype (active x V) := Fintype.ofFinite _
  have hx := free_active (h.snc.sncAt x) z hz
  have hn := not_isUnit i z hz
  obtain ⟨u, hu⟩ := h.log_monomial x t ht Subtype.val_injective
    (fun i hi => ⟨⟨i, hi⟩, rfl⟩) z hz
  rw [hu, hx.multiplicity_mul ((ofDivisors V).isLog _) hn,
    multiplicity_of_isUnit_right ?_,
    hx.multiplicity_prod ((ofDivisors V).isLog _) hn]
  · simp [hx.multiplicity_pow ((ofDivisors V).isLog _) hn,
      hx.multiplicity_gen ((ofDivisors V).isLog _) hn]
  · exact (Group.isUnit u).map _

lemma isCoord_active {κ : Type} [_root_.Finite κ] (y : κ → X.Os x)
    (c : (f ≫ s).Chart x (Sum.elim ((ofDivisors V).α x ∘ z) y)) :
    Hom.IsCoord.{0} (h.log.stalkMap x)
      (((ofDivisors V).stalk x).logTerms (fun j : {j // j ≠ i} => z j) y) := by
  have hx' : f x ∈ D.support := by
    by_contra hn
    exact (h.ordinary_iff x).mp hn i i.2
  obtain ⟨t, ht⟩ := exists_generator (h.shape.base.snc.sncAt (f x)) ()
  have hb := h.shape.base.logCoord hx' ht
  have hx := free_active (h.snc.sncAt x) z hz
  have ha := (h.log ≫ toUnits _ s).isCoord_free (trivialAt_units _ _) hx c
  rw [LogSch.Hom.comp_stalkMap] at ha
  refine ha.relative_log (trivialAt_units _ _) ((ofDivisors V).isLog _) hx
    (not_isUnit i z hz) hb ?_
  change IsUnit (multiplicity (z i) (h.log.map x t) : X.Os x)
  rw [h.multiplicity_log i z hz ht, ← map_natCast ((f ≫ s).mapOs x)]
  exact (h.shape.unit ..).map _

end Active

lemma hasCoord : h.log.HasCoord := by
  refine ⟨(hasCoord_ofDivisors (toUnits _ (f ≫ s)) h.snc).cancel, fun x => ?_⟩
  by_cases hx : f x ∉ D.support
  · obtain ⟨y, c⟩ := (h.smooth x hx).exists_chart
    have hf : (h.log.stalkMap x).log.IsStrict :=
      .of_trivial _ (fun t => (trivialAt_ofOne hx t).map _) (h.trivialAt hx)
    exact (Hom.IsCoord.of_strict hf c.nilCoord).hasCoord
  · rw [h.ordinary_iff, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨z, -, cz, hz⟩ := exists_active_chart (h.snc.sncAt x)
    obtain ⟨y, c⟩ := cz.exists_chart
    exact (h.isCoord_active ⟨i, not_not.mp hi⟩ z hz y c).hasCoord

end Ncf

lemma NcfDiagram.hasCoord {ι J : Type} [Fintype ι] [SmallCategory J]
    {m : ι → ℕ} {F : J ⥤ SFT S} {V : ∀ j, ι → (F.obj j).X.IdealSheafData}
    (h : NcfDiagram s D m F V) :
    HasCoord h.log :=
  fun j => (h.ncf j).hasCoord

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PLRing.Hom

/-- Lifting a functional on log differentials through a tower with
coordinates. -/
lemma HasCoord.lift_linear {P Q R : PLRing.{0, 0}}
    {f : P.Hom Q} {g : Q.Hom R} {k : P.Hom R}
    (hg : HasCoord.{0} g) (hf : HasCoord.{0} f) (e : k = g.comp f)
    (cq : IsCancelMul Q.M) (cr : IsCancelMul R.M)
    (a : (Diff.rel f.log).Allows (Diff.rel k.log) g.log)
    {M : Type*} [AddCommMonoid M] [Module R.A M]
    (l : (Diff.rel f.log).Omega →ₛₗ[g.ring] M) :
    ∃ L : (Diff.rel k.log).Omega →ₗ[R.A] M, ∀ x, L (a.omegaMap x) = l x := by
  obtain ⟨_, _, z, hz⟩ := hf
  obtain ⟨_, _, y, hy⟩ := hg
  let b := hz.basis cq
  have h : IsCoord.{0} k (Sum.elim (g.term ∘ z) y) := e.symm ▸ hy.comp hz
  let c := h.basis cr
  have map (t) : a.omegaMap (f.dTerm t) = k.dTerm (g.term t) := by
    cases t with
    | inl => exact a.omegaMap_dx _
    | inr => exact a.omegaMap_dlog _
  have w (i) : a.omegaMap (b i) = c (.inl i) := by
    rw [show b i = _ from hz.basis_apply cq i, map]
    exact (h.basis_apply cr (.inl i)).symm
  let L := c.constr R.A (Sum.elim (l ∘ b) (fun _ => 0))
  have eq : L.comp a.omegaMap = l := b.ext fun i => by
    rw [LinearMap.comp_apply, w, Module.Basis.constr_basis]
    rfl
  exact ⟨L, DFunLike.congr_fun eq⟩

lemma HasCoord.lift_value {P Q R : PLRing.{0, 0}}
    {f : P.Hom Q} {g : Q.Hom R} {k : P.Hom R}
    (hg : HasCoord.{0} g) (hf : HasCoord.{0} f) (e : k = g.comp f)
    (cq : IsCancelMul Q.M) (cr : IsCancelMul R.M)
    (a : (Diff.rel f.log).Allows (Diff.rel k.log) g.log)
    {x : (Diff.rel f.log).Omega}
    (hx : ∃ l : (Diff.rel f.log).Omega →ₗ[Q.A] Q.A, l x = 1) :
    ∃ L : (Diff.rel k.log).Omega →ₗ[R.A] R.A, L (a.omegaMap x) = 1 := by
  obtain ⟨l, hl⟩ := hx
  let l' : (Diff.rel f.log).Omega →ₛₗ[g.ring] R.A :=
    { toFun := g.ring ∘ l
      map_add' := by simp
      map_smul' := by simp }
  obtain ⟨L, hL⟩ := hg.lift_linear hf e cq cr a l'
  exact ⟨L, (hL x).trans (show g.ring (l x) = 1 by rw [hl, map_one])⟩

end OAI.NumberTheory.Transcendence.PLRing.Hom
