module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PDProjection
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Normalization
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSupport

/-!
# Computing Poincaré pairing by integration

For a compactly supported form paired with a form on the open curve.
-/

@[expose] public section
noncomputable section

open TopologicalSpace

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
open Analytic Form Betti Zeta MixedTate.Modular

attribute [local irreducible] Cell.coh Cx.Hom.H

section

/-- A relative cohomology class represented by a form with zero restriction. -/
structure Rep {X D : Type} [TopologicalSpace X] [Plots X]
    [TopologicalSpace D] [Plots D]
    {b : C(D,X)} (hb : ∀ x, SmoothAt b x) {i : ℤ} (z : relCohom ℂ b i) (α : Form X) : Prop where
  cl : d α = 0
  van : pullGlobal b hb α = 0
  read : (relRestrictSmooth ℂ b hb).H i z = relIntegralClass b hb i α 0

variable {X D U E : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]
  [TopologicalSpace U] [Plots U] [TopologicalSpace E] [Plots E]
  {b : C(D,X)} {hb : ∀ x, SmoothAt b x} {i : ℤ} {α : Form X} {z : relCohom ℂ b i}

namespace Rep

lemma van' (h : Rep hb z α) : pullGlobal b hb α = d 0 := by rw [map_zero,h.van]

lemma proj (h : Rep hb z α) :
    (restrictSmooth ℂ X).H i (πH ℂ b i z) = integralClass i α := by
  rw [πH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← Cx.fiber.π_map _ _ (restrictSmooth_pull ℂ b hb).symm, ← relRestrictSmooth,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply,h.read,proj_relIntegralClass _ h.cl h.van']

lemma pull (h : Rep hb z α) (c : C(E,U)) (hc : ∀ x, SmoothAt c x)
    (f : C(U,X)) (hf : ∀ x, SmoothAt f x)
    (g : C(E,D)) (hg : ∀ x, SmoothAt g x) (w : f.comp c = b.comp g) :
    Rep hc (relPullH ℂ c b f g w i z) (pullGlobal f hf α) where
  cl := by erw [d_pull, h.cl, map_zero]
  van := by
    rw [← map_zero (pullGlobal g hg), ← h.van]
    erw [← Form.pull_comp, ← Form.pull_comp]
    apply pull_congr
    exact fun x _ => DFunLike.congr_fun w x
  read := by rw [relPullIntegral h.cl h.van' h.read c hc f hf g hg, map_zero]

lemma add_exact (h : Rep hb z α) (G : Form X) (hg : pullGlobal b hb G = 0) :
    Rep hb z (α + d G) := by
  have ev : pullGlobal b hb (d G) = d 0 := by
    erw [← hg, d_pull]
  refine ⟨by simp [h.cl], by simp [h.van, ev], ?_⟩
  have eq : relIntegralClass b hb i (d G) 0 = 0 := by
    simpa [hg] using relIntegralClass_d b hb i G 0
  rw [h.read]
  simpa only [add_zero,eq] using
    (relIntegralClass_add i h.cl h.van' (by simp) ev).symm

lemma neg (h : Rep hb z α) : Rep hb (-z) (-α) where
  cl := by simp [h.cl]
  van := by simp [h.van]
  read := by
    rw [map_neg,h.read]
    simpa using (relIntegralClass_smul i h.cl h.van' (-1)).symm

end Rep

abbrev SubRep {W : Set X} (x : subH ℂ W i) (α : Form X) : Prop :=
  Rep (b := subVal W) (fun _ => regAt_subtype_val) x α

lemma fromSub_rep {W : Set X} {x : subH ℂ W i} (h : SubRep x α)
    (hb : ∀ t, SmoothAt b t) (g : Set.range b ⊆ W) :
    Rep hb (fromSub ℂ b g i x) α := by
  have hp := h.pull b hb (.id X) (fun _ => regAt_id) (toSub b g)
    (fun _ => (hb _).subtype_mk _) rfl
  rw [show pullGlobal (ContinuousMap.id X) (fun _ => regAt_id) α = α from pull_id _] at hp
  exact hp

lemma subPull_rep {W : Set X} {x : subH ℂ W i} (h : SubRep x α)
    (j : C(U,X)) (hj : ∀ t, SmoothAt j t) :
    SubRep (subPull ℂ j (Set.mapsTo_preimage j W) i x) (pullGlobal j hj α) :=
  h.pull _ (fun _ => regAt_subtype_val) j hj _
    (fun _ => ((hj _).comp regAt_subtype_val).subtype_mk _) rfl

variable [CManifold X] [MetrizableSpace X]

lemma exists_subRep {W : Set X} (o : IsOpen W) (cl : d α = 0) (van : α.SupportedIn Wᶜ)
    (i : ℤ) : ∃ x : subH ℂ W i, SubRep x α := by
  have := cManifold_subtype o
  let hw : ∀ t, SmoothAt (subVal W) t := fun _ => regAt_subtype_val
  obtain ⟨x,hx⟩ := (qiso_relRestrictSmooth ℂ _ hw i).surjective
    (relIntegralClass _ hw i α 0)
  refine ⟨x,cl,?_,hx⟩
  apply Form.ext
  intro n p t hp
  erw [eval_pullGlobal hp.smoothAt, eval_zero]
  apply ZeroAt.eval_eq_zero
  exact van _ (not_not.mpr (p t).property)

variable [CManifold D] [MetrizableSpace D]

lemma Rep.unique (h : Rep hb z α) {z'} (h' : Rep hb z' α) : z = z' :=
  (qiso_relRestrictSmooth ℂ b hb i).injective (h.read.trans h'.read.symm)

variable [DrCmp]

lemma Rep.cup {z : relCohom ℂ b 1} (h : Rep hb z α) (ha : α.HasDeg 1)
    {β : Form X} (hβ : β.HasDeg 1) (hb' : d β = 0) {x}
    (hx : (restrictSmooth ℂ X).H 1 x = integralClass 1 β) :
    Rep hb (relCupRightH (show 1+1=2 by rfl) x z) (β * α) := by
  have left : Rep hb (relCupLeftH (show 1+1=2 by rfl) z x) (α * β) :=
    { cl := by simp [d_mul,h.cl,hb']
      van := by rw [map_mul,h.van,zero_mul]
      read := by
        rw [restrictSmooth_cup_eq_relIntegralClass _ h.cl h.van' hβ hb' h.read hx, zero_mul] }
  rw [relCupRightH_comm, hβ.comm ha]
  simpa using left.neg

lemma Rep.support [CManifold U] [MetrizableSpace U] [SupportProducts]
    {z : relCohom ℂ b 1} (h : Rep hb z α) (ha : α.HasDeg 1)
    {W : Set X} (o : IsOpen W) (van : α.SupportedIn Wᶜ) (g : Set.range b ⊆ W)
    (j : C(U,X)) (hj : ∀ t, SmoothAt j t) (p : SupportPair b j)
    {β : Form U} (hβ : β.HasDeg 1) (hb' : d β = 0) {x}
    (hx : (restrictSmooth ℂ U).H 1 x = integralClass 1 β)
    {κ : Form X} (cl : d κ = 0) (small : κ.SupportedIn Wᶜ)
    (ext : pullGlobal j hj κ = β * pullGlobal j hj α) :
    Rep hb (supportCup b j (show 1+1=2 by rfl) x z) κ := by
  obtain ⟨a,ar⟩ := exists_subRep o h.cl van 1
  obtain ⟨c,cr⟩ := exists_subRep o cl small 2
  have n := p.near g o
  have cu : n.cup (show 1+1=2 by rfl) x a = c := by
    apply (n.bijective ℂ 2).injective
    rw [n.cup_spec]
    have := cManifold_subtype (o.preimage j.continuous)
    refine Rep.unique ?_ (subPull_rep cr j hj)
    rw [ext]
    exact (subPull_rep ar j hj).cup (ha.pull ..) hβ hb' hx
  rw [h.unique (fromSub_rep ar hb g), p.supportCup_fromSub _ g n, cu]
  exact fromSub_rep cr hb g

end

/-! ### Extend the product by zero -/

lemma product_extension {X U : Type} [TopologicalSpace X] [Plots X]
    [TopologicalSpace U] [Plots U] [Nonempty U]
    (j : C(U,X)) (hj : ∀ t, SmoothAt j t) (e : Topology.IsOpenEmbedding j)
    (h : ∀ t, HolIsoAt j t)
    {K : Set X} (c : IsClosed K) (small : K ⊆ Set.range j)
    {α : Form X} (ha : α.HasDeg 1) (hv : α.SupportedIn K)
    {β : Form U} (hb : β.HasDeg 1) :
    ∃ κ : Form X, κ.HasDeg 2 ∧ κ.SupportedIn K ∧
      pullGlobal j hj κ = β * pullGlobal j hj α := by
  let R : Opens X := ⟨Set.range j, e.isOpen_range⟩
  obtain ⟨f,hf⟩ := e.injective.hasLeftInverse
  have hs : SmoothOn f R := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨g,hg,-,he⟩ := (h t).exists_inverse
    exact hg.smoothAt.congr (he.mono fun _ he' => (hf _).symm.trans (congrArg f he'))
  have l : R ≤ ⊤ := le_top
  let B := Form.pull (V := ⊤) f hs (fun _ _ => trivial) β
  have hsupp : (restr l α).SupportedIn K := by
    intro x hx
    by_cases ht : x ∈ R
    · exact eqAt_zero_iff.mp ((restr_eqAt l α ht).trans (hv x hx))
    · exact zeroAt_of_notMem ht
  obtain ⟨κ,hκ,ext⟩ := (hsupp.mul_left B).exists_extend c small
  have hu : SmoothOn j (⊤ : Opens U) := fun t _ => hj t
  have hm : Set.MapsTo j (⊤ : Opens U) R := fun t _ => ⟨t,rfl⟩
  have k : Form.pull j hu hm B = β := by
    dsimp only [B]
    erw [← Form.pull_comp]
    exact (pull_congr (f' := id) (fun t _ => hf t) _).trans (pull_id _)
  have eq : pullGlobal j hj κ = β * pullGlobal j hj α := by
    calc
      _ = Form.pull j hu hm (restr l κ) := (pull_restr l κ).symm
      _ = _ := by rw [(restr_eq_iff l).mpr (fun x _ => ext x), map_mul,k,pull_restr]

  refine ⟨proj 2 κ, hasDeg_proj .., hκ.proj _, ?_⟩
  have d : (β * pullGlobal j hj α).HasDeg 2 := hb.mul (ha.pull ..)
  rw [← show proj 2 (pullGlobal j hj κ) = _ from proj_pull 2 κ, eq, d.proj_eq, ite_eq_left rfl]

open Kahler

lemma trace_normalization [TracePurity] (norm : IntegrationNormalized)
    {T : Type} [TopologicalSpace T] [Plots T] [CManifold T]
    [MetrizableSpace T] [CompactSpace T] [ConnectedSpace T]
    {n : ℕ} (h : BettiRegular T) (dim : PureDim T n) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ x α, (restrictSmooth ℂ T).H (2*n) x = integralClass (2*n) α →
      compactTrace ℂ T n x = q * manifoldIntegral α := by
  obtain ⟨e,he⟩ := (compactTrace_bijective ℚ h dim).surjective 1
  obtain ⟨q,ne,tr⟩ := norm _ n dim e (fun hz => by rw [hz,map_zero] at he; exact zero_ne_one he)
  refine ⟨q,ne,fun x α hx => ?_⟩
  have y : x = ((q:ℂ) * manifoldIntegral α) •
      postH T (algebraMap ℚ ℂ).toSemilinearMap (2*n) e := by
    apply (qiso_restrictSmooth ℂ T _).injective
    rw [hx,tr,(restrictSmooth_linear ℂ).H_smul,postH_apply]
    rfl
  rw [y,map_smul,compactTrace_postH h dim,he,map_one,smul_eq_mul,mul_one]

variable {M : ℕ} (S : CurveModel M)

lemma pureDim_X : PureDim (S.X.pt Qc) 1 :=
  fun x => S.dim_X _ ▸ S.X.π.hasDim_an x

abbrev CurveRep (z : S.H) (α : Form (S.X.pt Qc)) : Prop :=
  Rep (Geo.smoothAtAn Qc S.bd) (Cell.pairB Qc ℂ 1 S.bd z) α

lemma rep_df (f : Forms M) : S.CurveRep (S.cuspClass f) (S.df f) where
  cl := S.df_closed f
  van := (S.pull_bd (S.df_deg f)).trans (map_zero _)
  read := S.read_cuspClass f

abbrev onOpen : Form (S.X.pt Qc) →ₐ[ℂ] Form (S.Y.pt Qc) :=
  pullGlobal _ (Geo.smoothAtAn Qc S.inc)

structure Away (α : Form (S.X.pt Qc)) : Prop where
  van : ∀ x, ∀ᶠ y in nhds (S.bd.an Qc x), α.ZeroAt y

/-- Pairing computed using compact support. -/
def CompactEval [DrCmp] (q : ℚ) : Prop :=
  ∀ {z α}, S.CurveRep z α → α.HasDeg 1 → S.Away α →
    ∀ {β : Form (S.Y.pt Qc)}, β.HasDeg 1 → d β = 0 →
      ∃ κ, S.onOpen κ = β * S.onOpen α ∧ S.Away κ ∧
        S.pairing (formH 1 β) z = q * manifoldIntegral κ

lemma exists_compact_eval [DrCmp] [AnRegular] [Poincare] (norm : IntegrationNormalized) :
    ∃ q, q ≠ 0 ∧ S.CompactEval q := by
  have : MetrizableSpace (S.X.pt Qc) := (Cell.drGood_an (Y := S.X) (algebraMap ℚ ℂ)).2
  have : MetrizableSpace (S.Y.pt Qc) := (Cell.drGood_an (Y := S.Y) (algebraMap ℚ ℂ)).2
  have : MetrizableSpace (S.BD.pt Qc) := (Cell.drGood_an (Y := S.BD) (algebraMap ℚ ℂ)).2
  have p := S.pdPair.compactPair Qc
  obtain ⟨q,ne,tr⟩ := trace_normalization norm p.regular S.pureDim_X
  refine ⟨q,ne,?_⟩
  intro z α hr ha hv β hb cl
  let W := interior {t | α.ZeroAt t}
  have hw : IsOpen W := isOpen_interior
  have g : Set.range (S.bd.an Qc) ⊆ W := by
    rintro _ ⟨x,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hv.van x)
  have v : α.SupportedIn Wᶜ := fun _ hx => interior_subset (not_not.mp hx : _ ∈ W)
  have hol : ∀ y, HolIsoAt (S.inc.an Qc) y := S.inc.hom.holIsoAt_an S.inc.over
  obtain ⟨κ,hκ,small,ext⟩ := product_extension _ (Geo.smoothAtAn Qc S.inc)
    p.openEmbedding hol hw.isClosed_compl ((Set.compl_subset_compl.mpr g).trans p.cover) ha v hb
  refine ⟨κ,ext,⟨fun x => (hw.eventually_mem (g ⟨x,rfl⟩)).mono fun _ hy =>
    small _ (not_not.mpr hy)⟩,?_⟩
  rw [pairing,Cell.dualPairB_apply,dualPair_apply,← p.compactTrace_πH S.pureDim_X hol]
  exact tr _ κ (hr.support ha hw v g _ (Geo.smoothAtAn Qc S.inc) p.toSupportPair hb cl
    (int_formH _ cl) (Normalization.d_top S.pureDim_X hκ) small ext).proj

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
