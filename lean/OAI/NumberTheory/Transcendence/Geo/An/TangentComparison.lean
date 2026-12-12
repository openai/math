module

public import OAI.NumberTheory.Transcendence.Geo.An.TangentManifold
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf

/-!
# Tangent comparison on analytification

The map `tgToTangent` evaluates an analytic tangent vector on algebraic
functions. It is bijective at smooth points, even for smoothness over
arbitrary base.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S T : Scheme.{0}}
  (f : X ⟶ Y)
  (π : X ⟶ S) {ρ : Y ⟶ T}
  {s : S.pt ℂ} {t : T.pt ℂ}

lemma anOs_mapOs (x : π.An s) (b : S.Os (π x.1.support)) :
    π.anOs x (π.mapOs _ b) = algebraMap ℂ _ ((π.pt x.1).evalOs b) := by
  obtain ⟨z,_,rfl⟩ := S.exists_regAt b
  change π.anRaw s (π.rawMap z) x = algebraMap ℂ _ ((π.pt x.1).eval z)
  rw [anRaw_base, x.2]

def tangentAOs (x : π.An s) : HolRing.Tangent (π.AOs x) →ₗ[ℂ] π.Tangent x.1 :=
  RingHom.Tangent.push (π.pt x.1).evalOs (π.anOs x)
    (RingHom.ext (π.anOs_mapOs x)) (RingHom.ext (π.value_anOs x))

lemma tangentAOs_apply (x : π.An s) (v) (a) :
    π.tangentAOs x v a = v (π.anOs x a) := rfl

def tgToTangent (x : π.An s) : Tg x →ₗ[ℂ] π.Tangent x.1 :=
  (π.tangentAOs x).comp (π.anHolOs x).tangent

lemma tgToTangent_apply (x : π.An s) (v : Tg x) (a) :
    π.tgToTangent x v a = v (π.anHolOs x (π.anOs x a)) := rfl

lemma tgToTangent_raw {x : π.An s} (v : Tg x) {z : X.Raw} (h : X.RegAt x.1.support z) :
    (π.tgToTangent x v).raw z = v.eval (fun p => p.1.eval z) :=
  congrArg v (π.anHolOs_anRaw h)

variable {π} {x : π.An s} {y : ρ.An t}

variable {ι : Type} [Fintype ι]

lemma tangentEval_tgToTangent (z : ι → X.Raw) (hz : ∀ i, X.RegAt x.1.support (z i)) (v : Tg x) :
    π.tangentEval x.1 (fun i => z i x.1.support) (π.tgToTangent x v) =
      derHol (fun p i => p.1.eval (z i)) x v := by
  have h : HolAt (fun p i => p.1.eval (z i)) x :=
    regAt_pi.mpr fun i => π.regAt_eval (hz i)
  funext i
  rw [derHol_apply h, derHol_scalar]
  exact π.tgToTangent_raw v (hz i)

lemma «SmoothAt».bijective_tgToTangent (hx : π.SmoothAt x.1.support) :
    Bijective (π.tgToTangent x) := by
  obtain ⟨z, hz, h⟩ := hx.exists_chart_raw
  apply (h.bijective_tangentEval.of_comp_iff' _).mp
  rw [Function.comp_def, funext (tangentEval_tgToTangent (x := x) z hz)]
  exact (bijective_derHol_iff ..).mpr (h.holIsoAt_an z hz).bijective_dHol

lemma bijective_tgToTangent (π : X ⟶ S) [Smooth π] (x : π.An s) :
    Bijective (π.tgToTangent x) :=
  (π.smoothAt _).bijective_tgToTangent

def «SmoothAt».tangentEquiv (hx : π.SmoothAt x.1.support) :
    Tg x ≃ₗ[ℂ] π.Tangent x.1 :=
  LinearEquiv.ofBijective _ hx.bijective_tgToTangent

@[simp] lemma «SmoothAt».tangentEquiv_apply (hx : π.SmoothAt x.1.support) (v : Tg x) :
    hx.tangentEquiv v = π.tgToTangent x v := rfl

lemma tgToTangent_dHol'_anSq (g : S ⟶ T) (w : f ≫ ρ = π ≫ g)
    (h : g.pt s = t) (e : f.pt x.1 = y.1) (v : Tg x) :
    ρ.tgToTangent y (dHol' (f.anSq g w h) (Subtype.ext e) v) =
      f.dPt g w e (π.tgToTangent x v) := by
  apply Tangent.ext_regAt
  intro z hz
  have hz' : Y.RegAt (f x.1.support) z := show Y.RegAt (f.pt x.1).support z from e.symm ▸ hz
  rw [ρ.tgToTangent_raw _ hz, dPt_raw, π.tgToTangent_raw v (hz'.map f _),
    dHol'_eval (f.regAt_anSq ..) _ _ (ρ.regAt_eval hz)]
  exact congrArg (Tg.eval v) (funext fun _ => Scheme.pt.eval_pt ..)

lemma tgToTangent_dHol_anSq (g : S ⟶ T) (w : f ≫ ρ = π ≫ g)
    (h : g.pt s = t) (v : Tg x) :
    ρ.tgToTangent _ (dHol (f.anSq g w h) x v) = f.dPt g w rfl (π.tgToTangent x v) :=
  tgToTangent_dHol'_anSq f g w h rfl v

section triangle

variable {q : Y ⟶ S} (w : f ≫ q = π)

lemma tgToTangent_dHol'_an {y : q.An s} (e : f.pt x.1 = y.1) (v : Tg x) :
    q.tgToTangent y (dHol' (f.an w) (Subtype.ext e) v) = f.relD w e (π.tgToTangent x v) :=
  tgToTangent_dHol'_anSq f (𝟙 S) (w.trans (Category.comp_id _).symm) (by simp) e v

lemma tgToTangent_dHol_an (v : Tg x) :
    q.tgToTangent _ (dHol (f.an w) x v) = f.relD w rfl (π.tgToTangent x v) :=
  tgToTangent_dHol'_an f w rfl v

lemma tgToTangent_comp_dHol_an (x : π.An s) :
    q.tgToTangent _ ∘ dHol (f.an w) x =
      f.relD w (w := (f.an w x).1) rfl ∘ π.tgToTangent x :=
  funext (tgToTangent_dHol_an f w)

lemma holImmersionAt_an_of_injective_relD (hx : π.SmoothAt x.1.support)
    (hd : Function.Injective (f.relD w (x := x.1) rfl)) :
    HolImmersionAt (f.an w) x := by
  apply HolImmersionAt.of_injective_dHol_of_hasDim hx.hasDim_an (f.regAt_an ..)
  apply Function.Injective.of_comp (f := q.tgToTangent _)
  rw [tgToTangent_comp_dHol_an]
  exact hd.comp hx.bijective_tgToTangent.1

lemma holImmersionAt_an (hx : π.SmoothAt x.1.support)
    (hf : (f.mapOs x.1.support).FormallyUnramified) :
    HolImmersionAt (f.an w) x :=
  f.holImmersionAt_an_of_injective_relD w hx (injective_relD w rfl hf)

lemma holImmersion_an [Smooth π] [FormallyUnramified f] :
    HolImmersion (f.an (s := s) w) :=
  fun _ => f.holImmersionAt_an w (π.smoothAt _)
    (formallyUnramified_iff_forall_mapOs.mp inferInstance _)

lemma holEmbedding_an [Smooth π] [IsPreimmersion f] :
    HolEmbedding (f.an (s := s) w) :=
  ⟨f.holImmersion_an w, f.isEmbedding_an w⟩

variable (hx : π.SmoothAt x.1.support) (hy : q.SmoothAt (f.an w x).1.support)
include hx hy

lemma smoothAt_iff_surjective_dHol :
    f.SmoothAt x.1.support ↔ Function.Surjective (dHol (f.an w) x) := by
  rw [smoothAt_iff_surjective_relD w rfl hx hy,
    ← Function.Surjective.of_comp_iff' hy.bijective_tgToTangent, tgToTangent_comp_dHol_an]
  exact (Function.Surjective.of_comp_iff _ hx.bijective_tgToTangent.2).symm

lemma formallyUnramified_iff_injective_dHol :
    (f.mapOs x.1.support).FormallyUnramified ↔ Function.Injective (dHol (f.an w) x) := by
  have fp : f.FPAt x.1.support :=
    FPAt.of_comp (g := q) (by rw [w]; exact hx.fpAt) hy.fpAt
  rw [formallyUnramified_iff_injective_relD w (x := x.1)
      (y := (f.an w x).1) rfl fp.essFiniteType,
    ← Function.Injective.of_comp_iff hy.bijective_tgToTangent.1 (dHol ..),
    tgToTangent_comp_dHol_an]
  exact (Function.Injective.of_comp_iff' _ hx.bijective_tgToTangent).symm

lemma etaleAt_iff_bijective_dHol :
    f.EtaleAt x.1.support ↔ Bijective (dHol (f.an w) x) := by
  rw [etaleAt_iff_bijective_relD w rfl hx hy,
    ← hy.bijective_tgToTangent.of_comp_iff', tgToTangent_comp_dHol_an]
  exact (hx.bijective_tgToTangent.of_comp_iff _).symm

lemma formallyUnramified_iff_holImmersionAt :
    (f.mapOs x.1.support).FormallyUnramified ↔ HolImmersionAt (f.an w) x :=
  ⟨f.holImmersionAt_an w hx, fun h =>
    (f.formallyUnramified_iff_injective_dHol w hx hy).mpr h.injective_dHol⟩

lemma etaleAt_iff_holIsoAt :
    f.EtaleAt x.1.support ↔ HolIsoAt (f.an w) x :=
  ⟨fun h => h.holIsoAt_an w, fun h => (f.etaleAt_iff_bijective_dHol w hx hy).mpr h.bijective_dHol⟩

end triangle

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

open Limits

variable {X Y S : Scheme.{0}} {s : S.pt ℂ}

def anFstHomeomorph (Y : Scheme.{0}) (s : S.pt ℂ) :
    (prod.fst : S ⨯ Y ⟶ S).An s ≃ₜ Y.pt ℂ where
  toFun z := Hom.pt prod.snd z.1
  invFun y := ⟨pt.prodPair s y, pt.fst_prodPair s y⟩
  left_inv z := Subtype.ext
    ((congrArg (pt.prodPair · _) z.2.symm).trans (pt.prodPair_eq z.1))
  right_inv y := pt.snd_prodPair s y
  continuous_toFun := (Hom.continuous_pt _).comp continuous_subtype_val
  continuous_invFun := continuous_induced_rng.mpr <|
    (pt.prodHomeomorph S Y).symm.continuous.comp (continuous_const.prodMk continuous_id)

@[simp]
lemma anFstHomeomorph_apply (z) :
    anFstHomeomorph Y s z = Hom.pt prod.snd z.1 := rfl

lemma holAt_anFstHomeomorph (z) : HolAt (anFstHomeomorph Y s) z :=
  (Hom.regAt_pt _ _).comp regAt_subtype_val

lemma holAt_anFstHomeomorph_symm (y) : HolAt (anFstHomeomorph Y s).symm y :=
  regAt_subtype.mpr ((pt.regAt_prodHomeomorph_symm _).comp (regAt_const.prodMk regAt_id))

lemma anFstHomeomorph_comp_an (f : X ⟶ S ⨯ Y) {π : X ⟶ S} (w : f ≫ prod.fst = π) :
    anFstHomeomorph Y s ∘ f.an w =
      fun x => (f ≫ prod.snd).pt x.1 :=
  funext fun _ => (pt.pt_comp ..).symm

/-- Applies in particular to an embedding into projective space over S. -/
lemma Hom.holEmbedding_of_prod (f : X ⟶ Y) (π : X ⟶ S) [Smooth π]
    [IsPreimmersion (prod.lift π f)] :
    HolEmbedding (fun x : π.An s => f.pt x.1) := by
  have h := (HolEmbedding.ofHomeomorph (anFstHomeomorph Y s)
    holAt_anFstHomeomorph holAt_anFstHomeomorph_symm).comp
      ((prod.lift π f).holEmbedding_an (prod.lift_fst ..))
  rwa [anFstHomeomorph_comp_an, prod.lift_snd] at h

end AlgebraicGeometry.Scheme
