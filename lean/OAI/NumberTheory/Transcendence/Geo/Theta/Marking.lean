module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Shrink
public import OAI.NumberTheory.Transcendence.Geo.Theta.Realize
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp

/-!
# Marking the theta variety
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry PSpace CategoryTheory Limits OAI.NumberTheory.Transcendence.Analytic Filter Topology

namespace OAI.NumberTheory.Transcendence.AGp

/-- A holomorphic additive chart is exponential in linear coordinates. -/
lemma exists_lower [ExpTheory] {S : Scheme.{0}} {s : S.pt ℂ} {G : AGp S} [Smooth G.alg.π]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [Plots E] [IsHolModel E]
    [FiniteDimensional ℂ E]
    (f : E →+ G.pt s) (hf : HolIsoAt ((G.rawEquiv s) ∘ f) 0) :
    ∃ e : E ≃ₗ[ℂ] G.Lie s, ∀ z, G.exp s (e z) = f z := by
  let F := G.rawEquiv s ∘ f
  let x := G.rawEquiv s 0
  have hx : F 0 = x := congrArg (G.rawEquiv s) (map_zero f)
  have hb {y} (hy : F 0 = y) : Function.Bijective (dHol' F hy) := by
    subst y
    exact hf.bijective_dHol
  let e := ((((tgModel _).symm.trans (LinearEquiv.ofBijective _ (hb hx))).trans
    (LinearEquiv.ofBijective _ ((G.alg.π.smoothAt _).bijective_tgToTangent (x := x)))).trans
    (Lie.tanEquiv G s).symm)
  refine ⟨e, fun z => ?_⟩
  let l := LinearMap.toSpanSingleton ℂ E z
  suffices IsLine (f.comp l.toAddMonoidHom) (e z) by
    exact this.exp.trans (congrArg f (one_smul ℂ z))
  have hd : HasDerivAt l z 0 := by
    simpa [l] using l.toContinuousLinearMap.hasDerivAt (x := 0)
  have hc : ContinuousAt f (l 0) := by
    rw [map_zero]
    exact ((regAt_rawEquiv_symm _).comp hf.holAt).continuousAt
  refine ⟨hc.comp hd.continuousAt, fun a ha => ?_⟩
  let g (y : G.alg.pt s) := y.val.eval a
  have hg : HolAt g x := G.alg.π.regAt_eval ha
  have hp : HolAt (g ∘ F) 0 := RegAt.comp (by rw [hx]; exact hg) hf.holAt
  change HasDerivAt ((g ∘ F) ∘ l)
    ((G.alg.π.tgToTangent x (dHol' F hx ((tgModel _).symm z))).raw a) _
  rw [Scheme.Hom.tgToTangent_raw _ _ ha, dHol'_eval hf.holAt _ _ hg, tgModel_symm_eval _ hp]
  exact HasFDerivAt.comp_hasDerivAt _ (by rw [map_zero]; exact hp.analyticAt.differentiableAt.hasFDerivAt) hd

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.Theta.Power

open Exponential.Siegel Matrix
open scoped Matrix.Norms.Elementwise

variable {S : Scheme.{0}} {g : ℕ} {P : Power g} {E : S.pt ℂ → Mat g → Prop}
variable {t : Mat g} {s : S.pt ℂ}

namespace FamilyModel

variable (M : FamilyModel P E)

private def em : Embedded S P.K := ⟨_,_,_,M.closed⟩
lemma ker (h : E s t) (z) :
    M.f h z = 0 ↔ ∃ v : Idx g → ℤ, W t *ᵥ (fun i => (v i : ℂ)) = z := by
  rw [← map_zero (M.f h), ← (M.A.rawEquiv s).injective.eq_iff]
  erw [← (M.em.injective_incl s).eq_iff]
  change M.j.pt (M.f _ z).val = M.j.pt (M.f _ 0).val ↔ _
  rw [M.eq, M.eq, Good.proj_eq_iff, sub_zero]
  refine exists_congr fun v => ?_
  change W t *ᵥ (fun i => (((v i : ℤ) : ℝ) : ℂ)) = z ↔ _
  simp

lemma continuous {X : Type*} [TopologicalSpace X]
    {b : X → S.pt ℂ} {u : X → Mat g} (hb : Continuous b) (hu : Continuous u)
    (he : ∀ x, E (b x) (u x)) {z : X → Vec g} (hz : Continuous z) :
    Continuous (fun x => (M.f (he x) (z x)).val) := by
  refine M.em.isEmbedding.continuous_iff.mpr ?_
  change Continuous (fun x => (M.A.alg.π.pt _, M.j.pt _))
  simp only [M.eq, AGp.pt.property]
  refine hb.prodMk (continuous_iff_continuousAt.mpr fun x => ?_)
  have hx := M.good (he x)
  have hc : ContinuousAt (fun x => P.F (u x) (z x)) x :=
    (hx.analytic_uncurry _).continuousAt.comp (f := fun x => (u x, z x)) (hu.prodMk hz).continuousAt
  have : Nonempty P.K := (Function.ne_iff.mp (hx.F_ne 0)).nonempty
  exact ((CP.regAt_proj (k := .hol) (hx.F_ne _)).continuousAt.comp (f := fun x => P.F (u x) (z x)) hc).congr
    (.of_forall fun y => CP.proj_of_rep ((M.good (he y)).rep _))

variable [AGp.ExpTheory]

lemma exists_mark (h : E s t) :
    ∃ m : M.A.Mark s (Idx g), m.Integral ∧ m.J = C t ∧
      ∀ v : Coord g, M.A.exp s (m.real v) = M.f h (WReal t v) := by
  have : Smooth M.em.π := M.av.smooth
  have := M.av.smooth
  obtain ⟨e,he⟩ := AGp.exists_lower (M.f h)
    ((M.good h).iso (Z := M.em) M.dim (M.eq h) 0)
  have eq z : e z ∈ M.A.lattice s ↔ ∃ v : Idx g → ℤ, W t *ᵥ (fun i => (v i : ℂ)) = z := by
    change M.A.exp s (e z) = 0 ↔ _
    rw [he,M.ker]
  exact ⟨AGp.Mark.ofLie (M.good h).siegel e eq, AGp.Mark.ofLie_integral _ _ _,
    AGp.Mark.ofLie_J .., fun _ => he _⟩

include M in
lemma realization (h : E s t) : Nonempty (P.Realization t s) := by
  obtain ⟨m,hi,hJ,he⟩ := M.exists_mark h
  refine ⟨M.A,M.av,M.j,M.closed,m,hi,hJ,M.good h,fun z => ?_⟩
  obtain ⟨v,rfl⟩ := (M.good h).siegel.WEquiv.surjective z
  rw [AGp.Mark.lie_WEquiv,he,M.eq]
  exact (M.good h).rep _

lemma family {D : Loc g} {t₀ : Mat g} (B : SchFT qbar) [Smooth B.π] [IsAffine B.X]
    [ConnectedSpace (B.pt qc)]
    {E : B.X.pt ℂ → Mat g → Prop} (N : FamilyModel P E)
    (o : B.pt qq) (τ : B.pt qc → Mat g) {U : Set (B.pt qc)}
    (hU : IsOpen U) (ho : qlift o ∈ U)
    (hc : ContinuousOn τ U) (he : τ (qlift o) = t₀)
    (hm : ∀ s ∈ U, τ s ∈ loc D) (h : ∀ s ∈ U, E s.val (τ s))
    (hs : ∀ V ∈ 𝓝 (qlift o), ∃ W, IsOpen W ∧ (loc D ∩ W).Nonempty ∧
      ∀ z ∈ loc D ∩ W, IsArithmetic z → ∃ s : B.pt qq, qlift s ∈ U ∩ V ∧ τ (qlift s) = z) :
    Nonempty (FamilyData D t₀) := by
  choose m hi hj hex using fun s : U => N.exists_mark (h _ s.property)
  refine ⟨B,‹_›,‹_›,‹_›,o,N.A,N.av,U,hU,ho,τ,hc,he,hm,m,hi,hj,?_,_,?_,fun i s => N.three i s.val,?_,hs⟩
  · simp only [hex]
    apply N.continuous
    · exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    · exact hc.domRestrict.comp continuous_fst
    · exact WReal_continuous.comp ((hc.domRestrict.comp continuous_fst).prodMk continuous_snd)
  · exact fun i => (N.level i).hom.continuous_pt.comp continuous_subtype_val
  · intro i s
    rw [← (m s).real_single, ← map_smul, hex, ← Ready.third_val]
    exact N.level_eq _ _

end FamilyModel

variable [AGp.ExpTheory] [SmoothChow] [ParamSmooth] [PropagateConnected]

lemma field_realization {k : Type} [Field k] [IsAlgClosed k] (q : (Sp k).pt ℂ)
    (h : P.Good t)
    (v : Rational g → P.K → k) (hv : ∀ x, q.toRingHom ∘ v x = P.G t x) :
    Nonempty (P.Realization t q) := by
  obtain ⟨K,rfl⟩ := h.kit
  let o : Scheme.Hom.An (𝟙 (Sp k)) q := SFT.basePt q
  have hm : Matches K v q K.t := ⟨h,K.grid.detects,fun x _ => hv x⟩
  let I : Input P (𝟙 _) q :=
    ⟨K,v,o,fun _ => K.t,rfl,regAt_const,.of_forall fun s => by
      rw [show s.val = q from (Scheme.pt.pt_id _).symm.trans s.property]
      exact hm⟩
  obtain ⟨N⟩ := I.field
  exact N.realization ⟨Scheme.pt.pt_id _, (Scheme.pt.pt_id q).symm ▸ hm⟩

end OAI.NumberTheory.Transcendence.Theta.Power

namespace OAI.NumberTheory.Transcendence.Theta

theorem RealizePoints.assemblyStep [AGp.ExpTheory] [SmoothChow] [ParamSmooth] [PropagateConnected] :
    RealizePoints where
  complex h := Power.field_realization _ h _ (fun _ => by rw [Sp.toRingHom_pt]; rfl)
  arithmetic {g t P} h ha :=
    Power.field_realization _ h (fun x i => ⟨_, P.G_mem ha x i⟩) (fun _ => by rw [qc,Sp.toRingHom_pt]; rfl)

end OAI.NumberTheory.Transcendence.Theta
