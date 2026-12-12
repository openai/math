module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.WeierstrassSpec
public import OAI.NumberTheory.Transcendence.Modularity.EC.Short
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Lattice
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Classification
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ

/-!
# Weierstrass curves and abelian varieties

Bridge via complex uniformization and classification by j.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry UpperHalfPlane PeriodPair
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open AGp

variable (τ : ℍ)

local notation "b" => Sp.pt (RingHom.id ℂ)

def expLine : ℂ →+ (Short τ).agp.pt b :=
  ((Short τ).agpPoints (RingHom.id ℂ)).symm.toAddMonoidHom.comp (unif τ)

lemma expLine_val (z) :
    (expLine τ z).val = (Short τ).lift (RingHom.id ℂ) (unif τ z) := rfl


set_option backward.isDefEq.respectTransparency false in
lemma expLine_hol : HolAt (expLine τ) 0 := by
  obtain ⟨a,ha⟩ := (punct_off (stdPair τ) 0).exists
  have : HolAt (expLine τ) a := by
    apply regAt_pt_iff.mpr
    simp only [expLine_val]
    apply (Limits.prod.lift (Short τ).scheme.π (Short τ).emb).regAt_pt_comp_iff.mp
    apply Scheme.pt.regAt_prod_iff.mpr
    simp only [← Scheme.pt.pt_comp, Limits.prod.lift_fst,Limits.prod.lift_snd,π_lift,emb_lift]
    refine ⟨regAt_const, CP.regAt_of_rep
      (Cubic.hol_vec (holAt_of_analyticAt (ana_X ha))
        (holAt_of_analyticAt ((ana_Y ha).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)))
        (regAt_const (c := 1))) ?_⟩
    filter_upwards [off_lat ha] with t ht
    rw [unif_aff ht]
    exact rep_aff ..
  have hf : HolAt (fun z => expLine τ (z+a)) 0 :=
    RegAt.comp (by simpa : HolAt (expLine τ) (0+a)) (regAt_id.add regAt_const)
  simpa [map_add] using hf.sub (regAt_const (c := expLine τ a))


lemma expLine_zero (z : ℂ) : expLine τ z = 0 ↔ z ∈ lat τ :=
  (((Short τ).agpPoints (.id ℂ)).symm.map_eq_zero_iff (x := unif τ z)).trans unif_zero

variable [ExpTheory]

lemma shortStd : ∃ p : Std (Short τ).agp b τ,
    ∀ z, (Short τ).agp.exp b (p.e z) = expLine τ z := by
  obtain ⟨t,ht⟩ := Cubic.tangent_curve _ ((regAt_rawEquiv _).comp (expLine_hol τ))
    (congrArg ((Short τ).agp.rawEquiv b) (map_zero (expLine τ)))
  let v : (Short τ).agp.Lie b := ⟨t⟩
  have hp : IsLine (expLine τ) v := ⟨(expLine_hol τ).continuousAt,ht⟩
  have hv : v ≠ 0 := by
    intro e
    obtain ⟨a,ha⟩ := (punct_off (stdPair τ) 0).exists
    exact ha ((expLine_zero τ a).mp (by rw [ExpTheory.line hp,e,smul_zero,map_zero]))
  have hinj : Function.Injective (LinearMap.toSpanSingleton ℂ _ v) := by
    rw [injective_iff_map_eq_zero]
    exact fun z h => (smul_eq_zero.mp h).resolve_right hv

  let e := LinearEquiv.ofBijective _ ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Module.finrank_self ℂ).trans (dim_agp (Short τ)).symm)).mp hinj⟩
  have ex (z) : (Short τ).agp.exp b (e z) = expLine τ z := (ExpTheory.line hp z).symm
  exact ⟨⟨e,fun z => by rw [AGp.mem_lattice,ex,expLine_zero]⟩,ex⟩

omit [ExpTheory] in
lemma expLine_apply (z) :
    (Short τ).agpPoints (.id ℂ) (expLine τ z) = unif τ z :=
  AddEquiv.apply_symm_apply _ _

theorem ShortHom.assemblyStep [HomTheory] : ShortHom where
  scale {τ τ' c} h := by
    obtain ⟨p,hp⟩ := shortStd τ
    obtain ⟨q,hq⟩ := shortStd τ'
    let l := q.e.toLinearMap.comp
      (((LinearMap.mul ℂ ℂ) c).comp p.e.symm.toLinearMap)
    have map (z) : l (p.e z) = q.e (c*z) := by
      change q.e (c * p.e.symm _) = _
      rw [LinearEquiv.symm_apply_apply]
    obtain ⟨g,hg⟩ := HomTheory.full (Short τ).av (Short τ').av l (by
      intro v
      obtain ⟨z,rfl⟩ := p.e.surjective v
      rw [map,q.mem,p.mem]; exact h z)
    obtain ⟨f,rfl⟩ := Hom.agp_surjective g
    refine ⟨f, fun z => ?_⟩
    have hx := f.agpPoints_pt (.id ℂ) ((Short τ).agp.exp b (p.e z))
    rw [pt_exp,hg,map,hq, hp,expLine_apply,expLine_apply] at hx
    exact hx.symm


lemma std_j_iff {k : Type} [Field k] (E : EC k) (i : k →+* ℂ) :
    Nonempty (Std E.agp (Sp.pt i) τ) ↔ j τ = i E.j := by
  have main (τ') (h : j τ' = i E.j) : Nonempty (Std E.agp (Sp.pt i) τ') := by
    obtain ⟨σ⟩ := (j_iff (Short τ') (E.map i)).mp (by rw [short_j,h]; exact (E.toWeierstrassCurve.map_j i).symm)
    obtain ⟨p,_⟩ := shortStd τ'
    exact ⟨(p.transferIso σ.agp).transfer _ ((E.cart i).d_mem_lattice (by simp))⟩
  refine ⟨?_,main τ⟩
  rintro ⟨p⟩
  obtain ⟨τ',h⟩ := surj_j (i E.j)
  obtain ⟨q⟩ := main τ' h
  exact (p.same_j q).trans h

omit [ExpTheory] in
lemma curve_agp (E : EC qbar) : EllipticCurve E.agp := ⟨E.av, E.dim_agp⟩

lemma jInvariant_eq (E : EC qbar) : jInvariant E.agp = E.j := by
  obtain ⟨τ,h⟩ := surj_j (jInvariant E.agp)
  exact h.symm.trans ((E.std_j_iff τ (algebraMap qbar ℂ)).mp (E.curve_agp.std_j.mp h))


end OAI.NumberTheory.Transcendence.Modularity.EC

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Modularity

theorem WeierstrassBridge.assemblyStep [AGp.ExpTheory] [EllipticClassification] : WeierstrassBridge where
  curve := EC.curve_agp
  j_eq := EC.jInvariant_eq
  coverage A h := by
    classical
    let c : qbar := ⟨_,EllipticClassification.alg h⟩
    let E : EC qbar := ⟨WeierstrassCurve.ofJ c⟩
    have e : E.j = c := WeierstrassCurve.ofJ_j _
    exact ⟨E,(EllipticClassification.iso E.curve_agp h).mp (by rw [E.jInvariant_eq,e])⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
