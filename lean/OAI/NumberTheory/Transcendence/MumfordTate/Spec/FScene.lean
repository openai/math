module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FProfiles
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FPaths
public import OAI.NumberTheory.Transcendence.MumfordTate.H.FTMonodromy

/-! # The specialization scene from the étale fundamental group -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Chart

open H.FT Curves AlgebraicGeometry Site

variable {r : ℕ} (c : Chart r)

abbrev embAt {x : c.U} {K : Type} [Field K]
    {s : K →+* ℂ} {φ : c.R →+* K} (h : s.comp φ = c.ev x) (σ : GalAt s) :=
  c.decEmb x σ.val (by rw [← h]; exact fun b => σ.property (φ b))

def decAt {x : c.U} {K : Type} [Field K]
    {s : K →+* ℂ} {φ : c.R →+* K} (h : s.comp φ = c.ev x) :
    GalAt s →* c.GroupAt x where
  toFun σ := (c.embAt h σ).path
  map_one' := EtEmbedding.id_path
  map_mul' σ τ := EtEmbedding.comp_path (c.embAt h τ) (c.embAt h σ)

variable [EtaleAnFacts]

abbrev view : View c.f c.a where
  Γ := c.GroupAt c.a
  loop := c.path

abbrev scene : c.Scene where
  view := c.view
  dec p _ _ _ _ h := (Mon.based (c.path p)).comp (c.decAt h)

omit [EtaleAnFacts] in
private lemma based_refl {S : Scheme.{0}} {x : S.GeomPt} {p : EtPath x x}
    (e : p = FPath.refl (S := EtSite S) x) (g : EtPath x x) : Mon.based p g = g := by
  change (p.trans g).trans p.symm = g
  subst p
  rw [FPath.refl_trans]
  exact FPath.trans_refl _

lemma generate' (g : c.GroupAt c.a) :
    ∃ τ : GalAt (algebraMap ℚ ℂ),
      ((Mon.based (c.path (.refl c.a))).comp (c.decAt c.ev_a.symm) τ)⁻¹ * g ∈
        closure (Set.range c.path) := by
  obtain ⟨σ,hσ⟩ := c.generate g
  let τ : GalAt (algebraMap ℚ ℂ) := ⟨σ, RingHom.congr_fun
    (Subsingleton.elim (σ.toRingHom.comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ))⟩
  refine ⟨τ, ?_⟩
  suffices ((Mon.based (c.path (.refl c.a))).comp (c.decAt c.ev_a.symm)) τ =
      (c.decEmb c.a σ (c.a_fix σ)).path by
    rw [this]; exact hσ
  exact based_refl (p := c.path (.refl c.a)) (Arch.path_refl c.base) (c.decAt c.ev_a.symm τ)

omit [EtaleAnFacts] in
private lemma dense_based {S : Scheme.{0}} {x y : S.GeomPt} (p : EtPath x y)
    {H : Type} [Group H] (f : H →* EtPath y y) (d : DenseRange f) :
    DenseRange ((Mon.based p).comp f) := by
  have h : Function.Surjective (Mon.based p) := by
    refine fun g => ⟨(p.symm.trans g).trans p, ?_⟩
    change (p.trans _).trans p.symm = _
    simp only [FPath.trans_assoc, FPath.trans_symm, FPath.trans_refl]
    rw [← FPath.trans_assoc, FPath.trans_symm, FPath.refl_trans]
  exact h.denseRange.comp d (Mon.continuous_based _)

lemma dense' (s : FracPol r →+* ℂ) (p : πpath c.a (c.gener s)) :
    DenseRange ((Mon.based (c.path p)).comp (c.decAt (c.ev_gener s).symm)) := by
  refine dense_based _ _ ?_
  have hi : Function.Injective (c.ev (c.gener s)) := by
    rw [ev_gener]
    exact s.injective.comp c.gen_injective
  refine c.dense_dec _ hi (c.decAt (c.ev_gener s).symm).range ?_
  intro σ hσ
  have e : σ.toRingHom.comp s = s := by
    apply c.gener_ext
    rw [RingHom.comp_assoc, ← c.ev_gener]
    exact RingHom.ext hσ
  exact ⟨⟨σ,RingHom.congr_fun e⟩,rfl⟩

lemma scene_goodGroup : c.scene.GoodGroup :=
  ⟨fun p q => Arch.path_trans c.base p q, c.generate', c.dense'⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Chart
