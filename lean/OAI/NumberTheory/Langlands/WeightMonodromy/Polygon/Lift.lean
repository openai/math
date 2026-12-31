module

public import OAI.NumberTheory.Langlands.CrisAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.InvariantLift.Invariant
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.LocalWeil.Dense

/-!
# From WD invariants to Galois invariants

Over p if all labels are ≤ 0, crystalline periods fixed by φ lie
in Fil⁰, hence are actual vectors by the fundamental property.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open ArithmeticGeometry.Langlands
open LinearMap Function

private lemma double {k E X A B C D : Type} [Field k] [Field E] [Algebra k E]
    [AddCommGroup X] [Module E X]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : B →ₗ[k] D)
    (he : Exact f (g.prod h)) (x : PT k E X B)
    (hg : PT.map LinearMap.id g x = 0)
    (hh : PT.map LinearMap.id h x = 0) :
    ∃ y, PT.map LinearMap.id f y = x := by
  apply (PT.exact_right E X he x).mp
  rw [show g.prod h = ((inl k C D).comp g + (inr k C D).comp h) by
    ext; all_goals simp]
  rw [PT.map_add_right, LinearMap.add_apply]
  rw [← LinearMap.id_comp (LinearMap.id : X →ₗ[E] X)]
  rw [← PT.map_map, ← PT.map_map, hg, hh, map_zero, map_zero, add_zero]


variable [PeriodRings] [PeriodRingFacts] [LocalWDData]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal K)}

local notation "E" => QpBar p

omit [LocalWDData] in
private lemma period (hp : (resChar K).val = p)
    (hx : X.LocalGeometric)
    (ht : ∀ τ i, i ∈ X.localHT τ → i ≤ 0)
    (w : X.DCrisFixed (pGal K p hp)) (hw : w ≠ 0) :
    ∃ v : X, v ≠ 0 ∧ ∀ g, X.ρ g v = v := by
  let i := pGal K p hp
  let e := (IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BdR p)).toLinearMap
  have full : X.DdRFil i 0 = X.DdR i := by
    have hi : IsOpen (Set.range i) :=
      ((pClosure K p hp).isOpenEmbedding_galMap (finite_pClosure K p hp)).isOpen_range
    rw [(hx.dRAdmissible hp).DdRFil_full hi, neg_zero]
    intro τ
    obtain ⟨τ, rfl⟩ := ((pClosure K p hp).labelEquiv (isometry_pClosure K p hp)).surjective τ
    exact ht τ
  have ⟨hcr, hφ⟩ := (X.mem_DCrisFixed i).mp w.property
  have wd : PT.map LinearMap.id e w.val ∈ X.DdR i :=
    (FRep.map_right_mem_periods_iff _ (fun g y => (BdR.smul_cris (i g) y).symm)
      (BCris.injective _)).mpr hcr
  rw [← full] at wd
  obtain ⟨z, hz⟩ := wd.2
  let φ := (BCris.phi p).toLinearMap
  let q := (BdR.fil p 0).mkQ
  let a := Algebra.linearMap ℚ_[p] (BCris p)
  have he : Exact a ((φ - LinearMap.id).prod (q.comp e)) := by
    intro y
    change (φ y - y, q (e y)) = 0 ↔ _
    rw [Prod.mk_eq_zero, sub_eq_zero, show q (e y) = Submodule.Quotient.mk (e y) from rfl,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact BCris.constants y h₁ (BdR.mem_fil_zero.mp h₂)
    · rintro ⟨r, rfl⟩
      refine ⟨(BCris.phi p).commutes _, ?_⟩
      rw [show e (a r) = algebraMap ℚ_[p] (BdR p) r from
        (IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BdR p)).commutes _,
        Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ BdR.one_mem_fil
  obtain ⟨y, hy⟩ := double a _ _ he w.val
    (by rwa [PT.map_sub_right, PT.map_id, LinearMap.sub_apply, sub_eq_zero])
    (by
      rw [← LinearMap.id_comp (LinearMap.id : X →ₗ[E] X), ← PT.map_map, ← hz,
        PT.map_map, show q.comp (BdR.fil p 0).subtype = 0 by ext x; simp [q],
        PT.map_zero_right]; rfl)
  obtain ⟨v, rfl⟩ := (PT.rid ℚ_[p] E X).symm.surjective y
  rw [PT.rid_symm_apply, PT.map_tmul, LinearMap.id_apply,
    show a 1 = 1 from map_one (algebraMap _ _)] at hy
  refine ⟨v, fun hv => hw (Subtype.ext ?_), fun g => ?_⟩
  · rw [← hy, hv, map_zero]; rfl
  · rw [← hy] at hcr
    have hm := hcr g
    rw [FRep.diag_tmul, (BCris.action i).one] at hm
    exact PT.tmul_left_injective ℚ_[p] E (show (1 : BCris p) ≠ 0 from one_ne_zero) hm

open WeilDegree LocalWeil

public theorem invariantLift [LocalWDTheory] [LocalWDCrisAPI] : InvariantLift := by
  constructor
  rintro p _ K _ _ _ X hx ht ⟨v, hv, hn, hf⟩
  let w : X.localWD.eulerPart := ⟨⟨v, hn⟩, fun g => Subtype.ext (hf g)⟩
  have hw : w ≠ 0 := fun h => hv (congrArg (fun z : X.localWD.eulerPart => z.val.val) h)
  have hwf (g) : X.localWD.eulerPart.ρ g w = w := Subtype.ext (Subtype.ext (hf g))
  by_cases hp : (resChar K).val = p
  · obtain ⟨e⟩ := (hx.localWDCris _ (isometry_pClosure K p hp)).fixed
    apply period hp hx ht (e.symm ⟨w, by rw [mem_ker, LinearMap.sub_apply, hwf, id_apply,
      sub_self]⟩)
    exact (map_ne_zero_iff _ e.symm.injective).mpr fun h => hw (congrArg Subtype.val h)
  obtain ⟨e⟩ := hx.localWD_eulerPart hp
  refine ⟨(e w).val, fun h => (map_ne_zero_iff e e.injective).mpr hw (Subtype.ext h), fun g => ?_⟩
  refine (Module.Free.chooseBasis (QpBar p) X).ext_elem fun j =>
    (denseRange_toGalois K).induction_on g (isClosed_eq
      (hx.isContinuous (e w).val ((Module.Free.chooseBasis (QpBar p) X).coord j)) continuous_const) fun a => ?_
  have he := e.isIntertwining _ _ a w
  rw [hwf] at he
  rw [show X.ρ (toGalois K a) (e w).val = (e w).val from congrArg Subtype.val he.symm]

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon
