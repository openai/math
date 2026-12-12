module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalTheta
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Geo.Smooth.Morse
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaAnalytic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Data.Finsupp.Encodable

/-!
# Consequences of the intrinsic value field

Restrict to a subdomain: the value-field bound ensures our
criterion applies. Also we obtain the desired compatibility
with étale local coordinates.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets
open AlgebraicGeometry Analytic Exponential.Siegel
open CategoryTheory Function Filter Topology
open scoped Matrix.Norms.Elementwise

local notation "k" => (qbar : Type)
local notation "IF" => IntermediateField k ℂ
namespace Global
variable {X Y Z : Var}


variable {g : ℕ} {D : Loc g} {Γ : Level D}
variable {u : Dom D → pts X}


open TopologicalSpace Scheme.IdealSheafData

lemma finite_image [IsIntegral Y.X] (p : Y ⟶ X) [IsFinite p.hom] :
    ∃ (Z : Var) (i : Z ⟶ X), IsIntegral Z.X ∧ IsClosedImmersion i.hom ∧
      Set.range (p.pt : pts Y → _) = Set.range i.pt ∧
      topologicalKrullDim Z.X = topologicalKrullDim Y.X := by
  let x := p.hom ⊤
  let I := vanishingIdeal (Closeds.closure {x})
  let a := I.subschemeι
  have : IsSFT a := {}
  let Z : Var := ⟨_, a ≫ X.π⟩
  let i : Z ⟶ X := ⟨a,rfl⟩
  have hi y : y ∈ Set.range a ↔ y ≤ x := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.symm
  have mono : Monotone p.hom := fun _ _ h =>
    ((Scheme.le_iff_specializes.mp h).map p.hom.continuous)
  have strict : StrictMono p.hom := by
    intro b c h
    refine lt_of_le_not_ge (mono h.le) (fun g => ?_)
    have e := (Specializes.antisymm (Scheme.le_iff_specializes.mp g)
      (Scheme.le_iff_specializes.mp (mono h.le))).eq
    let s := p.hom ⁻¹' {p.hom c}
    have : DiscreteTopology s := (p.hom.isDiscrete_preimage_singleton _).1
    have w : (⟨c,rfl⟩ : s) ⤳ (⟨b,e⟩ : s) :=
      IsInducing.subtypeVal.specializes_iff.mp h.le
    exact h.ne' (congrArg Subtype.val w.eq)
  refine ⟨Z,i,inferInstanceAs (IsIntegral I.subscheme), inferInstanceAs (IsClosedImmersion a), ?_, ?_⟩
  · ext y
    rw [SFT.Hom.ac_mem_range, SFT.Hom.ac_mem_range, show i.hom = a from rfl, hi]
    exact ⟨by rintro ⟨_,e⟩; rw [← e]; exact mono le_top, fun h =>
      (Scheme.le_iff_specializes.mp h).mem_closed p.hom.isClosedMap.isClosed_range ⟨⊤,rfl⟩⟩
  obtain ⟨z,hz⟩ := (hi x).mpr le_rfl
  change topologicalKrullDim I.subscheme = _
  rw [Scheme.dim_eq_height (fun y : Y.X => le_top), Scheme.dim_eq_height (x := z),
    ← a.height_of_isClosedImmersion, hz]
  · exact congrArg _ (le_antisymm (X.π.height_apply_le ..)
      (Order.height_le_height_apply_of_strictMono _ strict _))
  · intro t
    rw [← a.le_iff_of_isPreimmersion, hz]
    exact (hi _).mp (Set.mem_range_self _)

theorem coord [Smooth X.π] (x : pts X) (hx : Arith x) :
    ∃ y : pts X → (Fin (cdim x) → ℂ), LocalCoord x y := by
  obtain ⟨p,hp⟩ := (arith_iff_point x).mp hx
  have e : x.1.support = p.1.support := by rw [← hp, Scheme.pt.support_map]
  have d : cdim x = X.π.rdim p.1.support := by rw [← e]; exact X.π.cdim_an x
  obtain ⟨z,hr,hc,hz⟩ := (X.π.smoothAt _).exists_chart_eval_zero p.1
    (by rw [p.property]; exact Scheme.pt.surjective_eval_id) d.symm
  refine ⟨_,?_,z, by rw [e]; exact hr, by rw [e]; exact hc, EventuallyEq.rfl⟩
  funext i
  rw [← hp, Scheme.pt.eval_map, hz, map_zero]; rfl

section Subdomain
variable [NormalizeImage] [FiniteRET] [SliceThetaUniform]
  [Borel] [CMDensity] [CMArithmetic] [FiniteTheta]

theorem subdomain [CompactTransfer]
    (hΓ : GoodLevel D Γ) (hu : Model D Γ X u)
    (E : Loc g) (sub : loc E ⊆ loc D) (ne : (loc E).Nonempty) :
    ∃ (Z : Var) (i : Z ⟶ X),
      IsIntegral Z.X ∧ IsClosedImmersion i.hom ∧
      Set.range (u ∘ Set.inclusion sub) = Set.range i.pt ∧
      ∀ z : Dom E, topologicalKrullDim Z.X = cdim z := by
  have := dom_manifold D
  have := dom_manifold E
  have := dom_connected ne
  obtain ⟨Δ,hΔ,w⟩ := CompactTransfer.common hΓ sub ne
  let j := Set.inclusion sub
  have seed : Seed Δ (u ∘ j) := by
    refine ⟨hu.qp,hu.smooth,fun z => (hu.iso _).holImmersionAt.comp (dom_imm sub z), ?_, ?_,
      fun z => hu.special (j z), ?_⟩
    · intro K hK
      obtain ⟨A,hA,a⟩ := (proper hu).refine hΓ hΓ.commensurable.2.relIndex_ne_zero K hK
      obtain ⟨L,hL,l⟩ := CompactTransfer.transfer hΔ (hA.image continuous_subtype_val)
        (by rintro _ ⟨z,_,rfl⟩; exact z.2.1)
      refine ⟨L,hL, fun z hz => ?_⟩
      obtain ⟨e,⟨γ,act⟩,he⟩ := a (j z) hz
      exact l z γ ⟨_,he,act _⟩
    · intro e he
      obtain ⟨_,h,f⟩ := w e he
      exact funext fun z => (congrArg u (f z)).trans (congrFun (invariant hu h) _)
    · obtain ⟨_,_,_,_,_,_,h⟩ := FiniteTheta.system (g := g) ∅ Set.finite_empty
      exact fun z => (height_le_of_vf_le (intrinsic hΓ hu h (j z)).le).trans (theta_height h z)
  obtain ⟨Y,p,v,_,int,d,f,e,s,_⟩ := normalize hΔ seed
  obtain ⟨Z,i,a,b,r,D⟩ := finite_image p
  exact ⟨Z,i,a,b, by rw [← e, Set.range_comp, s.range_eq, Set.image_univ, r],
    fun z => D.trans (d z)⟩

end Subdomain

open IntermediateField
open scoped Cardinal
variable {ι : Type} [Finite ι]

lemma baire_relation {M : Type} [TopologicalSpace M] [Plots M]
    (x : M) (y : M → (ι → ℂ)) (hy : HolIsoAt y x)
    (f : M → ℂ) (hf : HolAt f x)
    (dep : ∀ᶠ z in 𝓝 x, ¬ AlgebraicIndependent k (fun i : Option ι => i.elim (f z) (y z))) :
    ∃ p : MvPolynomial (Option ι) k, p ≠ 0 ∧
      ∀ᶠ z in 𝓝 x, MvPolynomial.aeval (fun i => i.elim (f z) (y z)) p = 0 := by
  obtain ⟨r,hr,hl,_⟩ := hy.exists_symm
  have w := hr.holAt.continuousAt.tendsto
  rw [show r (y x) = x from hl.eq_of_nhds] at w
  let := Fintype.ofFinite ι
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hr.eventually.and (w.eventually (hy.eventually.and (hf.eventually.and dep))))
  let B := Metric.ball (y x) d
  let V := fun z => fun i : Option ι => i.elim (f (r z)) (y (r z))
  let P := MvPolynomial (Option ι) k
  have ha (p : P) : AnalyticOnNhd ℂ (fun z => MvPolynomial.aeval (V z) p) B := by
    intro z hz
    obtain ⟨a,b,c,_⟩ := h z hz
    refine .aeval_mvPolynomial (f := V) ?_ p
    rintro (_|i)
    · exact (c.comp a.holAt).analyticAt
    · exact (regAt_pi.mp (b.holAt.comp a.holAt) i).analyticAt
  have : Countable P := AddMonoidAlgebra.coeffEquiv.injective.countable
  let C (p : {p : P // p ≠ 0}) : Set B := {z | MvPolynomial.aeval (V z) p.val = 0}
  have openB : IsOpen B := Metric.isOpen_ball
  have := openB.baireSpace
  have : Nonempty B := ⟨⟨_,Metric.mem_ball_self hd⟩⟩
  obtain ⟨p,z,hz⟩ := nonempty_interior_of_iUnion_of_closed (f := C)
    (fun p => isClosed_eq (ha p.val).continuousOn.domRestrict continuous_const)
    (Set.eq_univ_of_forall fun z => by
      have := mt algebraicIndependent_iff.mpr (h z z.2).2.2.2
      push Not at this
      obtain ⟨p,hp,n⟩ := this
      exact Set.mem_iUnion.mpr ⟨⟨p,n⟩,hp⟩)
  have e := (ha p.val).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball ..).isPreconnected z.2 (by
      rw [← openB.isOpenEmbedding_subtypeVal.map_nhds_eq]
      exact mem_interior_iff_mem_nhds.mp hz)
  refine ⟨_,p.2, ?_⟩
  filter_upwards [hl, hy.holAt.continuousAt (Metric.ball_mem_nhds _ hd)] with t ht hb
  rw [← show r (y t) = t from ht]
  exact e hb

omit [Finite ι] in
lemma coord_iso (x : pts X) {y : pts X → (ι → ℂ)} (hy : LocalCoord x y) :
    HolIsoAt y x :=
  let ⟨_,_,h,c,e⟩ := hy
  (c.holIsoAt_an _ h).congr e.symm

lemma point_dep [Smooth X.π] (x : pts X) {y : pts X → (ι → ℂ)}
    (iso : HolIsoAt y x) (V : Option ι → ℂ) (h : ∀ i, V i ∈ vf x) :
    ¬ AlgebraicIndependent k V := by
  intro hai
  let := Fintype.ofFinite ι
  have le := height_le x
  rw [height_vf, Cardinal.toENat_le_natCast, ← bot_relDegree, iso.cdim_eq,
    (pureDim_model _ _).cdim_eq] at le
  have lt : (#ι) < #(Option ι) := by simp
  apply lt.not_ge
  refine (mk_le_relDegree (ai_bot.mpr hai) (L := vf x) ?_).trans ?_
  · simpa [acl_eq_self]
  · simpa [Cardinal.mk_fintype] using le

variable [NormalizeImage] [FiniteRET] [SliceThetaUniform]
  [Borel] [CMDensity] [CMArithmetic] [FiniteTheta]

theorem theta_fit (hΓ : GoodLevel D Γ) (hu : Model D Γ X u)
    (z : Dom D) {y : pts X → (ι → ℂ)}
    (hy : LocalCoord (u z) y) :
    ThetaFit D z (y ∘ u) := by
  have := hu.smooth
  have i := coord_iso _ hy
  have j := i.comp (hu.iso z)
  refine ⟨hy.1, j, fun a b h => ?_⟩
  refine baire_relation _ _ j (fun t => θ₀ a t.1 / θ₀ b t.1) ?_ ?_
  · exact (holAt_of_analyticAt ((z.2.1.analyticAt_θ₀ _).div (z.2.1.analyticAt_θ₀ _) h)).comp
      (f := Subtype.val) regAt_subtype_val
  obtain ⟨w,_,_,e⟩ := hy.2
  filter_upwards [(hu.iso z).holAt.continuousAt.eventually (i.eventually.and e)] with t ht
  refine point_dep _ ht.1 _ ?_
  rintro (_ | n)
  · exact theta_mem_model hΓ hu t a b
  · change y (u t) n ∈ _
    rw [ht.2]
    exact eval_mem_vf ..
