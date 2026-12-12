module

public import OAI.NumberTheory.Transcendence.Geo.Log.OpenSpec
public import OAI.NumberTheory.Transcendence.Geo.Log.Boundary

import OAI.NumberTheory.Transcendence.Geo.Log.Barrier
import OAI.NumberTheory.Transcendence.Geo.Log.TwistExact
import OAI.NumberTheory.Transcendence.Deep.Frob.LiftExchange
import OAI.NumberTheory.Transcendence.Geo.Log.Open
import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh
import OAI.NumberTheory.Transcendence.Geo.Log.FormsBC
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
import OAI.NumberTheory.Transcendence.Geo.QC.Affine

/-!
# Algebraic comparison for an SNC boundary

In characteristic zero the strict open restriction induces a
quasi-isomorphism on derived sections from logarithmic to ordinary.
-/

open CategoryTheory AlgebraicGeometry Filter Topology

noncomputable section

namespace OAI.NumberTheory.Transcendence

open LogSch LogFam

private lemma affine_of_local {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (h : ∀ x : X, ∃ t : X.Raw, X.RegAt x t ∧
      ∀ᶠ p in 𝓝 x, p ∈ Set.range f ↔ IsUnit (t p)) :
    IsAffineHom f := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨t,r,hn⟩ := h x
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (r.eventually.and hn)
  obtain ⟨U,a,hx,i⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V,ho⟩) hx
  have rt : X.RegOn U t := fun _ hy => (hV (i hy)).1
  refine ⟨U,hx,a,?_⟩
  have e : U ⊓ f.opensRange = U ⊓ X.unitOpen t := by
    ext p
    exact and_congr_right (fun hp => ((hV (i hp)).2).trans (rt p hp).mem_unitOpen.symm)
  rw [← f.isAffineOpen_iff_of_isOpenImmersion, f.image_preimage_eq_opensRange_inf,
    inf_comm, e, rt.unitOpen_eq]
  exact a.basicOpen _

variable {ι : Type}

namespace LogFam

variable {K : Type} [Field K] [CharZero K]
    {A B : LogFam (units (Sp K))} {D : ι → A.X.IdealSheafData}

variable (h : A.Boundary D)
include h

omit [CharZero K] in
private lemma raw (x : A.X) (i : ι) :
    ∃ m : A.log.Raw, A.log.RegAt x m ∧
      ∀ᶠ p in 𝓝 x, (D i).stalk p = Ideal.span {A.total.α p (m p)} := by
  induction h using Boundary.inductionOn with
  | case D f s =>
    obtain ⟨m,hm⟩ := LogSch.exists_generator (s.sncAt x) i
    obtain ⟨m,r,rfl⟩ := (ofDivisors D).log.sheets.exists_regAt m
    refine ⟨m, r, ((s.sncAt x).fgAt i).eventually_eq
      (Scheme.IdealSheafData.fgAt_span_singleton
        ((ofDivisors D).X.regAt_𝒪.mp (PrelogSh.raw_regAt r))) hm⟩

omit [CharZero K] in
private lemma free_all (x : A.X) (z : ι → A.total.M x)
    (hz : ∀ i, (D i).stalk x = Ideal.span {A.total.α x (z i)}) : (A.log.stalk x).IsFreeChart z := by
  induction h using Boundary.inductionOn with | case _ _ s =>
    exact LogSch.free_all (s.sncAt x) z hz

private lemma barrier [Fintype ι] (x : A.X) (z : ι → A.total.M x)
    (hz : ∀ i, (D i).stalk x = Ideal.span {A.total.α x (z i)}) :
    A.diff.Barrier x (∏ i, z i) := by
  classical
  have F : Module.Free (A.X.Os x) (A.diff.stalk x).Omega := (h.vb x).free
  have log := A.total.isLog x
  have chart := free_all h x z hz
  intro n
  conv => rhs; rw [map_prod, ← Finset.prod_pow]
  refine Diff.twistExact_monomial (A := A.X.Os x) (D := A.diff.stalk x)
    (θ := (A.diff.stalk x).dlog _) log ?_ chart
    (fun i => isRegular_iff_mem_nonZeroDivisors.mpr
      ((h.snc.sncAt x).generator_regular i (hz i))) (fun _ => n) (Diff.d_Dlog ..) ?_
  · rintro _ ⟨y,rfl⟩
    exact (((units _).isLog _).isUnit_iff.mp (trivialAt_units _ _ y)).map _
  · intro i ni v e j hj
    rw [e, chart.multiplicity_pow log ni, chart.multiplicity_prod log ni]
    let f := (IsLocalRing.residue (A.X.Os x)).comp (A.π.hom.spStalk x)
    simpa [chart.multiplicity_gen log ni] using
      (f.injective.ne (Nat.cast_injective (R := K) |>.ne hj.ne'))

variable (j : B ⟶ A) [IsOpenImmersion j.hom.hom]
    (hj : j.hom.IsStrict)
    (r : ∀ p, p ∈ Set.range j.hom.hom ↔ ∀ i, p ∉ (D i).support)

include r

omit [IsOpenImmersion j.hom.hom] in
private lemma punctured (x : A.X) :
    ∃ z : A.log.Raw, A.log.RegAt x z ∧
      (∀ᶠ p in 𝓝 x, p ∈ Set.range j.hom.hom ↔ IsUnit (A.log.raw z p)) ∧
      A.diff.Barrier x (z x) := by
  have := h.snc.finite
  let := Fintype.ofFinite ι
  choose z rz hz using raw h x
  refine ⟨∏ i, z i, Finset.prod_induction _ _ (fun _ _ p q => p.mul q)
    (A.log.sheets.regAt_one x) (fun i _ => rz i), ?_, ?_⟩
  · filter_upwards [eventually_all.mpr hz] with p hp
    rw [r, map_prod, Finset.prod_apply, IsUnit.prod_univ_iff]
    refine forall_congr' fun i => ?_
    rw [Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, not_not, hp i]
    exact Ideal.span_singleton_eq_top
  · rw [Finset.prod_apply]
    exact barrier h x _ (fun i => (hz i).self_of_nhds)

include hj

private lemma qiso : j.allows.map.cx.rg.Qiso := by
  have : IsAffineHom j.hom.hom := affine_of_local _ (fun x => by
    obtain ⟨z,rz,n,-⟩ := punctured h j r x
    exact ⟨_, A.X.regAt_𝒪.mp (PrelogSh.raw_regAt rz), n⟩)
  have q (i) := (h.vb.piece i).qc
  have bc (i) : (j.allows.pieceMap i).IsBC := fun y => (j.omegaBC_open hj y).piece i
  have b := B.diff.isGE.boundedBelow
  apply CxSh.Arrow.qisoRg_of_Radjoint _ b
  have e := CxSh.pushToR_qiso_affine _ j.hom.hom b
    (fun i => ⟨(B.diff.piece i).action, (bc i).qc (q i)⟩)
  refine e.comp (f := j.allows.map.cx.base.adjoint _ rfl) (fun x => ?_)
  obtain ⟨z,rz,n,hb⟩ := punctured h j r x
  exact j.allows.qiso_barrier
    (fun i y => (bc i y).bijective (j.hom.bijective_stalkMap'_ring y _ rfl))
    (fun i => q i x) rz n hb

attribute [local irreducible] CxSh.Arrow.rg

public lemma Boundary.qiso_open :
    (j.eval DiffSpace.derived).Qiso :=
  qiso h j hj r

end LogFam

namespace Geo.LogOpenComparison

attribute [local irreducible]
  DiffSpace.derived LogFam.space LogFam.Map.space

public theorem assemblyStep [DivisorFacts] : LogOpenComparison := by
  intro K _ _
  rintro ⟨X⟩
  have : IsOpenImmersion X.logJ.hom.hom := inferInstanceAs (IsOpenImmersion X.j.hom)
  exact X.boundary.qiso_open X.logJ X.logJ_strict X.range

end Geo.LogOpenComparison

end OAI.NumberTheory.Transcendence
