module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.ViewProof

/-! # Effective affine schemes

Affine schemes can be recognized and identified by isomorphism search.
This also allows computations at a symbolic point in terms of
evaluation of global functions. We also give enumeration of charts
and atlases.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.AffineProof

open AGFrame Symbolic

/-! ## Explicit affine presentations -/

lemma space : GoalOf @AffineAPI.space := by
  unfold AP.space; eff

lemma coord : GoalOf @AffineAPI.coord := by
  eff_intro' R P U i
  eff_aux eff_apply introReg
  simp only [AP.eval_coord]; eff

@[local effect] lemma apGlobal [ViewAPI] :
    Can (ERING R, INPUT P : AP R, getE P.global) := by
  eff_intro' R P
  eff_change getE (RingView.taut P).global
  eff

lemma obj [ViewAPI] : GoalOf @AffineAPI.obj := by
  eff_intro' R P
  eff_split
  · eff
  eff_split
  · eff
  eff_split
  · eff_apply specIdMaps (v := RingView.taut P) eff_snd <;> eff
  · eff_apply specIdMaps (v := RingView.taut P) eff_fst <;> eff

lemma hom [ViewAPI] : GoalOf @AffineAPI.hom := by
  eff_intro' R A P x +hx
  eff_have : getE (P.hom x)
  · eff_aux eff_apply ViewAPI.atPoint (v := RingView.taut P) A x
    eff_apply hx
  unfold AP.atPt
  eff

lemma point [ViewAPI] : GoalOf @AffineAPI.point := by
  eff_intro' R A P φ
  eff_apply ViewAPI.point (v := RingView.taut P) A φ <;> eff


/-! ## Global sections -/

section
variable [SchAPI] [CatAPI] [RegAPI] [FullMapAPI]

lemma viewMap : GoalOf @AffineAPI.viewMap := by
  eff_intro' R X Y f
  eff_aux eff_obtain v _ := ViewProof.view R Y
  eff_aux eff_obtain w _ := ViewProof.view R X
  have e : f.hom.appTop.hom.comp (Sp.adj Y.π) = Sp.adj X.π :=
    RingHom.ext fun r => (Sp.adj_comp f.hom Y.π r).symm.trans
      (congrArg (fun g => Sp.adj g r) f.over)
  eff_apply ViewProof.relative R _ _ v _ _ _ e w <;> eff

variable [ViewAPI]

lemma affinePtIso :
    Can (SL D A δ G, ERING R, ESCH R X,
      INPUT (P : AP R) (_e : X ≅ P.obj), ALL x : X.X.pt A,
        kBase G x.evalΓ ⟶ₑ kPt G X x) := by
  eff_intro' D A δ G R X P e x
  eff_have : kPt G P.obj (e.hom.hom.pt x)
  · eff_aux eff_apply specOfBase D A δ G R _ _ (RingView.taut P)
    eff_intro s
    erw [show _ = x.evalΓ (e.hom.hom.appTop (P.global s)) from
      (Scheme.pt.evalΓ_global (e.hom.hom.pt x) s).symm]
    eff
  rw [← Scheme.pt.pt_id x, ← id_hom, ← e.hom_inv_id, comp_hom, Scheme.pt.pt_comp]
  eff


lemma affinePt :
    Can (SL D A δ G, ERING R, ESCH R X, ALL [IsAffine X.X],
      ALL x : X.X.pt A, kBase G x.evalΓ ⟶ₑ kPt G X x) := by
  eff_intro' D A δ G R X x
  eff_aux eff_obtain p _ := ViewProof.findAffine R X
  eff_apply affinePtIso (P := p.1) p.2 <;> eff

lemma ofAppTop : GoalOf @AffineAPI.ofAppTop := by
  eff_intro' R S X Y f
  eff_aux eff_apply introFull
  eff_intro' A ρ G x _
  eff_aux eff_apply affinePt
  eff_intro s
  rw [Scheme.pt.evalΓ_pt]; eff


lemma isoSpec : GoalOf @AffineAPI.isoSpec := by
  eff_intro' R X
  let S := Γ(X.X,⊤)
  eff_have t : fullMapData X (base (Sp S)) X.X.toSpecΓ
  · rw [show X.X.toSpecΓ = Sp.adj.symm (RingHom.id (Γ(X.X,⊤))) by
      rw [← Sp.adj_toSpecΓ, Equiv.symm_apply_apply]]
    eff
  eff_split
  · eff_apply t
  eff_split
  · eff_apply t
  eff_aux eff_apply introFull
  eff_intro' A ρ G x h
  eff_aux eff_apply affinePt
  have e : X.X.toSpecΓ.pt (X.X.isoSpec.inv.pt x) = Sp.pt ρ := by
    rw [← Scheme.pt.pt_comp, show X.X.toSpecΓ = X.X.isoSpec.hom from rfl, Iso.inv_hom_id]
    exact h
  erw [← Scheme.pt.toRingHom_pt_toSpecΓ, e, Sp.toRingHom_pt]
  eff

end


/-! ## Charts, atlases, affine tests -/

variable [SchAPI] [SubAPI]

@[local effect] lemma charts : GoalOf @AffineAPI.charts := by
  eff_intro' R X
  eff_enum fun p : Σ P : AP R, {f : P.obj ⟶ X // IsOpenImmersion f.hom} =>
    @AGChart.mk R _ X p.1 p.2.1 p.2.2
  · exact fun c => ⟨⟨_,_,c.immersion⟩,rfl⟩
  · eff
  · eff

omit [SchAPI] in
@[local effect] lemma chartOpen :
    Can (ERING R, ESCH R X, INPUT c : AGChart X, getE c.U) := by
  unfold AGChart.U; eff

open TopologicalSpace

@[local effect] lemma atlases : GoalOf @AffineAPI.atlases := by
  eff_intro' R X
  eff_enum fun p : Σ n, {c : Fin n → AGChart X // ⊤ ≤ ⨆ i, (c i).U} =>
    ⟨p.1,p.2.1,fun x => Opens.mem_iSup.mp (p.2.2 (show x ∈ (⊤ : X.X.Opens) from trivial))⟩
  · exact fun a => ⟨⟨_,a.chart,fun x _ => Opens.mem_iSup.mpr (a.cover x)⟩,rfl⟩
  · eff
  · eff


variable [CatAPI]

omit [SubAPI] in
@[local effect] lemma affine : GoalOf @AffineAPI.affine := by
  simp only [AP.isAffine_iff]; eff

@[local effect] lemma affineOpen : GoalOf @AffineAPI.affineOpen := by
  eff_intro' R X U
  eff_change semi (IsAffine (X.openSub U).X)
  eff

lemma affineOpens : GoalOf @AffineAPI.affineOpens := by
  eff_intro' R X
  eff_change enumerate {U : X.X.Opens // IsAffineOpen U}
  eff

lemma affineHom [FullMapAPI] : GoalOf @AffineAPI.affineHom := by
  eff_intro' R X Y f
  have h (c : AGChart Y) : IsAffineOpen c.U := isAffineOpen_opensRange _
  eff_semi_via ∃ a : AGAtlas Y, ∀ i, IsAffineOpen (f.hom ⁻¹ᵁ (a.chart i).U)
  · eff
  · constructor
    · rintro ⟨a,hf⟩
      apply isAffineHom_of_forall_exists_isAffineOpen
      intro y
      obtain ⟨i,e⟩ := a.cover y
      exact ⟨_,e,h _,hf i⟩
    · intro
      exact ⟨Classical.ofNonempty,fun _ => (h _).preimage _⟩


theorem assemblyStep [FullMapAPI] [RegAPI] [ViewAPI] : AffineAPI where
  affine := affine
  affineOpen := affineOpen
  affineOpens := affineOpens
  affineHom := affineHom
  obj := obj
  coord := coord
  hom := hom
  point := point
  space := space
  charts := charts
  atlases := atlases
  isoSpec := isoSpec
  view := ViewProof.view
  viewMap := viewMap
  ofAppTop := ofAppTop

end OAI.NumberTheory.Transcendence.Effective.AffineProof
