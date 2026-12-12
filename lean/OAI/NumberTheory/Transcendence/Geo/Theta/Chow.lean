module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Embedding
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
import OAI.NumberTheory.Transcendence.Geo.An.IFT

/-!
# Chow applied to the powered theta embedding

The projective image is a complex manifold: theta coordinates immerse
and separate modulo the lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Theta

open Exponential.Siegel Filter Matrix Topology
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {τ : Mat g}


open Analytic AlgebraicGeometry PSpace

namespace Power.Good

variable {P : Power g} (h : P.Good τ)

/-- The theta embedding, evaluated on the universal cover. -/
def proj (z : Vec g) : CP P.K :=
  ofVec (P.F τ z) (CP.unimod_iff_ne_zero.mpr (h.F_ne z))

lemma rep (z : Vec g) : Rep (h.proj z) (P.F τ z) := rep_ofVec ..

lemma proj_eq_iff (z w) : h.proj z = h.proj w ↔ z - w ∈ (per τ).range := by
  rw [eq_comm, (h.rep w).eq_iff (h.rep z)]
  constructor
  · rintro ⟨u, hu⟩
    exact h.separates (c := u) hu.symm
  · rintro ⟨n, hn⟩
    rw [show z = w + per τ n by rw [hn, add_sub_cancel], P.F_add_per h.siegel]
    exact ⟨(P.autom_ne τ n w).isUnit.unit, rfl⟩

lemma proj_add (z n) : h.proj (z + per τ n) = h.proj z := by
  rw [proj_eq_iff]
  exact ⟨n, by abel⟩

lemma hol_proj (z) : HolAt h.proj z :=
  CP.regAt_of_rep (holAt_iff.mpr (h.analytic_F z)) (.of_forall h.rep)

private def q : Vec g → Set.range h.proj :=
  Set.rangeFactorization _

private lemma hol_q (z) : HolAt h.q z :=
  regAt_subtype.mpr (h.hol_proj z)

private lemma compact_quotient : CompactSpace (Set.range h.proj) ∧ IsQuotientMap h.q := by
  have : CompactSpace (cell g) := isCompact_iff_compactSpace.mp isCompact_cell
  let f : cell g → Vec g := WReal τ ∘ Subtype.val
  have hf : Continuous f := h.siegel.WEquiv.continuous.comp continuous_subtype_val
  have hc : Continuous h.q := continuous_iff_continuousAt.mpr fun z => (h.hol_q z).continuousAt
  have hs : Function.Surjective (h.q ∘ f) := by
    rintro ⟨_, z, rfl⟩
    obtain ⟨n, x, hx, he⟩ := vec_shift_cell h.siegel z
    refine ⟨⟨x,hx⟩, Subtype.ext ?_⟩
    change h.proj (WReal τ x) = h.proj z
    rw [← he, proj_add]
  exact ⟨hs.compactSpace (hc.comp hf), .of_comp hf hc
    ((hc.comp hf).isClosedMap.isQuotientMap (hc.comp hf) hs)⟩

private lemma open_q : IsOpenMap h.q := by
  intro U hU
  rw [← h.compact_quotient.2.isOpen_preimage]
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨w, hw, he⟩
  obtain ⟨n, hn⟩ := (h.proj_eq_iff w z).mp (congrArg Subtype.val he)
  have : ∀ᶠ z' in 𝓝 z, z' + per τ n ∈ U :=
    (continuousAt_id.add continuousAt_const).eventually (hU.eventually_mem (by simpa [hn]))
  filter_upwards [this] with z' hz' using ⟨_, hz', Subtype.ext (h.proj_add _ _)⟩

lemma immersion : HolImmersion h.proj := by
  classical
  intro z
  let I := { ab : P.K × P.K // P.F τ z ab.2 ≠ 0 }
  let f (p : CP P.K) (i : I) := normVec i.val.2 p i.val.1
  have hf : HolAt f (h.proj z) :=
    regAt_pi.mpr fun i => (CP.regAt_normVec
      ((h.rep z).inChart_iff.mpr i.property.isUnit)).apply _
  have ha := (hf.comp (h.hol_proj z)).analyticAt
  have hi : Function.Injective (fderiv ℂ (f ∘ h.proj) z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    refine h.tangent v (z := z) fun a b hb => ?_
    let i : I := ⟨(a,b), hb⟩
    have e : (fun y => P.F τ y a / P.F τ y b) =ᶠ[𝓝 z]
        (fun y => (f ∘ h.proj) y i) := by
      filter_upwards [(h.analytic_coord z b).continuousAt.eventually_ne hb] with y hy
      exact (div_eq_iff hy).mpr
        (((h.rep y).mul_normVec ((h.rep y).inChart_iff.mpr hy.isUnit) a).symm.trans (mul_comm _ _))
    rw [e.fderiv_eq, fderiv_apply ha.differentiableAt, ContinuousLinearMap.comp_apply, hv, map_zero]
  exact .of_comp hf (h.hol_proj z) (.of_fderiv_injective (holAt_iff.mpr ha) hi)

private lemma iso_q (z) : HolIsoAt h.q z :=
  .of_map_nhds (.of_comp regAt_subtype_val (h.hol_q z) (h.immersion z))
    (h.open_q.map_nhds_eq (h.hol_q z).continuousAt).ge

lemma embedding_image : HolEmbedding (Subtype.val : Set.range h.proj → CP P.K) := by
  refine ⟨fun p => ?_, .subtypeVal⟩
  obtain ⟨z,rfl⟩ := h.compact_quotient.2.surjective p
  exact (h.iso_q z).holImmersionAt_comp_iff.mp (h.immersion z)

private lemma chowImage [SmoothChow] :
    ∀ᶠ D in atTop,
      CP.Cuts (Subtype.val : Set.range h.proj → CP P.K) D ∧
      CP.CutsTangent (Subtype.val : Set.range h.proj → CP P.K) D ∧
      CP.Extends (Subtype.val : Set.range h.proj → CP P.K) D := by
  have := h.compact_quotient.1
  have hdim : PureDim (Set.range h.proj) (Module.finrank ℂ (Vec g)) := by
    intro p
    obtain ⟨z,rfl⟩ := h.compact_quotient.2.surjective p
    exact (h.iso_q z).hasDim_iff.mp (pureDim_model _ z)
  have := hdim.cManifold
  exact SmoothChow.chow h.embedding_image

private lemma hol_section {D : ℕ} {f : Vec g → ℂ} (hf : P.Section τ D f) :
    ∃ s, CP.HolSection (Subtype.val : Set.range h.proj → CP P.K) D s ∧
      ∀ z, s (h.q z) (P.F τ z) = f z := by
  have aux (p : Set.range h.proj) :
      ∃ s : (P.K → ℂ) → ℂ, ∀ z, h.q z = p → ∀ a : ℂ, s (a • P.F τ z) = a ^ D * f z := by
    obtain ⟨w, rfl⟩ := h.compact_quotient.2.surjective p
    obtain ⟨i, hi⟩ : ∃ i, P.F τ w i ≠ 0 := Function.ne_iff.mp (h.F_ne w)
    refine ⟨fun v => (v i / P.F τ w i) ^ D * f w, fun z hz a => ?_⟩
    obtain ⟨n, hn⟩ := (h.proj_eq_iff z w).mp (congrArg Subtype.val hz)
    dsimp only
    rw [show z = w + per τ n by rw [hn, add_sub_cancel], hf.shift, P.F_add_per h.siegel,
      smul_smul, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi, mul_pow, mul_assoc]
  choose s hs using aux
  have sc (z) (v) (hrep : Rep (h.q z).val v) : ∃ a : ℂ, v = a • P.F τ z :=
    let ⟨u, hu⟩ := (h.rep z).exists_unit_smul hrep
    ⟨u, hu.symm⟩
  refine ⟨s, ⟨?_, ?_⟩, fun z => by simpa using hs _ z rfl 1⟩
  · intro p v hrep a _
    obtain ⟨z,rfl⟩ := h.compact_quotient.2.surjective p
    obtain ⟨b,rfl⟩ := sc z _ hrep
    rw [smul_smul, hs _ z rfl, hs _ z rfl, mul_pow, mul_assoc]
  · intro p v hv hr
    obtain ⟨z,rfl⟩ := h.compact_quotient.2.surjective p
    apply (h.iso_q z).regAt_comp_iff.mp
    obtain ⟨i, hi⟩ : ∃ i, P.F τ z i ≠ 0 := Function.ne_iff.mp (h.F_ne z)
    apply holAt_iff.mpr
    refine (((((hv.apply i).comp (h.hol_q z)).analyticAt.fun_div
      (h.analytic_coord z i) hi).fun_pow D).fun_mul (hf.analytic z)).congr ?_
    filter_upwards [(h.analytic_coord z i).continuousAt.eventually_ne hi,
      (h.hol_q z).continuousAt.eventually hr] with w hw hrep
    obtain ⟨a,ha⟩ := sc w _ hrep
    dsimp only [Function.comp_apply]
    rw [ha, hs _ w rfl, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hw]

/-- Chow consequences on the universal cover. -/
theorem chow [SmoothChow] :
    ∀ᶠ D in atTop, CP.Cuts h.proj D ∧ CP.CutsTangent h.proj D ∧
      ∀ f, P.Section τ D f → ∃ p : MvPolynomial P.K ℂ, p.IsHomogeneous D ∧
        ∀ z, f z = p.eval (P.F τ z) := by
  filter_upwards [h.chowImage] with D ⟨hc,ht,he⟩
  refine ⟨fun y v hr hv => ?_, fun z v hr w hw => ?_, fun f hf => ?_⟩
  · obtain ⟨p,rfl⟩ := hc y v hr fun Q hD hV =>
      hv Q hD fun z => hV (h.q z)
    exact p.property
  · obtain ⟨c,u,hc,hu,h0,h0',hr',hd⟩ := ht (h.q z) v hr w fun Q hD hV =>
      hw Q hD fun z => hV (h.q z)
    obtain ⟨g,hg,hl,hrg⟩ := (h.iso_q z).exists_inverse
    rw [← h0] at hg hrg
    refine ⟨g ∘ c, u, hg.comp hc, hu, by rw [Function.comp_apply,h0]; exact hl.self_of_nhds,
      h0', ?_,hd⟩
    filter_upwards [hr', hrg.comp_tendsto hc.continuousAt] with t hr ht
    change Rep (h.q (g (c t))).val _
    rw [show h.q _ = c t from ht]
    exact hr
  · obtain ⟨s, hs, hs'⟩ := h.hol_section hf
    obtain ⟨p, hp, hp'⟩ := he s hs
    exact ⟨p,hp,fun z => (hs' z).symm.trans (hp' (h.q z) _ (h.rep z))⟩

end Power.Good

end OAI.NumberTheory.Transcendence.Theta
