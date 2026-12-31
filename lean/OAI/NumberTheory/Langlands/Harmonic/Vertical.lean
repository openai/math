module

public import OAI.NumberTheory.Langlands.Palette.PaletteMap
public import OAI.NumberTheory.Langlands.Recital

/-!
# Signed real structure and transitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open LinearAlgebra.Langlands

open CompactlySupported HeckeLFunctions Arena Hyper CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K) {Y : Type} [TopologicalSpace Y]
  {P : Permission (TimeGroup K)}
  {C : Type 1} [SmallCategory C]
  (T : Trial ℝ C (H.Labels Y P)) {J : GrothendieckTopology C}
  (N : Cutoff)

private lemma conj_map {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (f : V →ₗ[ℝ] W) (x) :
    Complexif.conj (Complexif.map f x) = Complexif.map f (Complexif.conj x) :=
  Complexif.ext rfl (map_neg f _).symm

def jArrow :
    Palette.Arrow (starRingEnd ℂ) (H.palette Y P N) T.complex
      (H.palette Y P N) T.complex (𝟭 C) where
  base := H.jB N P.n
  trial := T.Conj
  compat x := by
    rw [palette_sigma, palette_sigma]
    change H.tensLabel Y P (H.sigmaB N P.n (H.jB N P.n x.val)) =
      Complexif.conj (H.tensLabel Y P _)
    rw [H.sigmaB_j x.prop]
    exact (conj_map _ _).symm

lemma jBridge (X : C) :
    (H.palette Y P N).Bridge T.complex (H.palette Y P N) T.complex
      (H.jB N P.n)
      (Complexif.conj : T.complex.M.obj X →ₗ⋆[ℂ] T.complex.M.obj X) :=
  (H.jArrow T N).fiber X

def jMap : CDGA.SHom (starRingEnd ℂ) (H.algebra N T) (H.algebra N T) :=
  (H.jArrow T N).map

lemma jMap_app (X) : (H.jMap T N).app X = (H.jBridge T N X).map := rfl

lemma jMap_sq (X x) :
    (H.jMap T N).app X ((H.jMap T N).app X x) =
      ((H.stage N T).internal.gr X).scale (-1) x := by
  rw [jMap_app, Palette.Bridge.map_map, ← Palette.sign_map]
  exact Palette.Bridge.congr _ _ (H.jB_sq N P.n) Complexif.conj_conj x

/-- Signed real structure. -/
def jH := (H.jArrow T N).onH (Lifts.id (J := J))

lemma jH_eq_semi (x : RingH J (H.algebra N T)) :
    H.jH T N x = RingH.semi (H.jMap T N) x :=
  RingH.cross_id _ x

lemma jH_sq (x : RingH J (H.algebra N T)) :
    H.jH T N (H.jH T N x) = RingH.post ((H.stage N T).internal.actAlg (-1)) x :=
  ((H.jArrow T N).comp Lifts.id (H.jArrow T N) Lifts.id ((H.palette Y P N).sign T.complex)
    (H.jB_sq N P.n) (fun X => Complexif.conj_conj (E := T.M.obj X)) x).trans (Palette.sign_onH _ _ _)

lemma jH_c₁ (g : T.Good J) (l) :
    H.jH T N (H.c₁ N g l) = H.c₁ N g (Complexif.conj l) := by
  have e : (H.jArrow T N).trial.lab (H.chLabel Y P l) =
      H.chLabel Y P (Complexif.conj l) := by
    change Complexif.conj (-Complexif.map _ l) = _
    erw [map_neg, conj_map]; rfl
  rw [c₁_apply, jH, Palette.Arrow.on_mark _ _ _ g.complex, e, c₁_apply]

/-! ## Transition in the per-leg cutoff -/

variable {N} {M : Cutoff} (h : M ≤ N)

lemma sigma_shrink {n : ℕ} {x} (hx : (H.B N n).gr.Homog 2 x) :
    H.sigmaB M n (H.shrinkB h n x) = H.sigmaB N n x :=
  (H.B_generates N).eq_pair ((H.sigmaB M n).comp (H.shrinkB h n).L)
    (H.sigmaB N n)
    (fun i j => by simp [shrinkB, pullB_form, sigmaB_single]) hx

def dropArrow :
    Palette.Arrow (.id ℂ) (H.palette Y P N) T.complex
      (H.palette Y P M) T.complex (𝟭 C) where
  base := H.shrinkB h P.n
  trial := Trial.Map.id _
  compat x := congrArg (H.tensLabel Y P) (H.sigma_shrink h x.prop)

lemma dropBridge (X : C) :
    (H.palette Y P N).Bridge T.complex (H.palette Y P M) T.complex
      (H.shrinkB h P.n) (.id (M := T.complex.M.obj X)) :=
  (H.dropArrow T h).fiber X

def dropMap : (H.algebra N T).Hom (H.algebra M T) :=
  (H.dropArrow T h).map.hom

lemma dropMap_app (X x) : (H.dropMap T h).app X x = (H.dropBridge T h X).map x := rfl

def dropH : (H.ambient N T J).Hom (H.ambient M T J) :=
  RingH.post (H.dropMap T h)

lemma dropH_eq (x : RingH J (H.algebra N T)) :
    H.dropH T h x = (H.dropArrow T h).onH Lifts.id x := by
  rw [Palette.Arrow.onH, RingH.cross_linear, RingH.pull_id]
  rfl

lemma dropH_id (x : RingH J (H.algebra N T)) :
    H.dropH T le_rfl x = x := by
  rw [dropH_eq]
  exact (H.dropArrow T le_rfl).identity (fun _ => DFunLike.congr_fun (H.pullB_id P.n N) _)
    (fun _ _ => rfl) x

lemma shrink_comp {L : Cutoff} (g : L ≤ M) (n x) :
    H.shrinkB g n (H.shrinkB h n x) = H.shrinkB (g.trans h) n x := by
  have e := H.pullB_comp (n := n) h (𝟙 _) g (𝟙 _)
  rw [Category.id_comp] at e
  exact (DFunLike.congr_fun e x).symm

lemma dropH_comp {L : Cutoff} (g : L ≤ M) (x : RingH J (H.algebra N T)) :
    H.dropH T g (H.dropH T h x) = H.dropH T (g.trans h) x := by
  rw [dropH_eq, dropH_eq, dropH_eq]
  exact (H.dropArrow T h).comp Lifts.id (H.dropArrow T g) Lifts.id (H.dropArrow T (g.trans h))
    (H.shrink_comp h g P.n) (fun _ _ => rfl) x

lemma drop_j (x : RingH J (H.algebra N T)) :
    H.jH T M (H.dropH T h x) = H.dropH T h (H.jH T N x) := by
  rw [dropH_eq, dropH_eq]
  exact (H.dropArrow T h).square Lifts.id (H.jArrow T M) (H.jArrow T N) (H.dropArrow T h)
    (H.jB_pull h (𝟙 _)) (fun _ _ => rfl) x

lemma drop_c₁ (g : T.Good J) (l) : H.dropH T h (H.c₁ N g l) = H.c₁ M g l := by
  rw [dropH_eq, c₁_apply, Palette.Arrow.on_mark _ _ _ g.complex, c₁_apply]
  rfl

namespace Prepared

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {d₀ : C_c(Y, ℝ) →ₗ[ℝ] ℝ} {d : C_c(Y, ℂ) →ₗ[ℂ] ℂ}
  {H T} (p : H.Prepared d₀ d J T)

lemma play_toR (N x) : p.play N (H.toR N P.n x) = (H.stage N T).base J x :=
  (p.input N).image_p x

lemma j_play (N x) : H.jH T N (p.play N x) = p.play N (H.jR P.n x) := by
  obtain ⟨x,rfl⟩ := (p.input N).surj x
  rw [play_toR, ← H.toR_j, play_toR]
  exact (H.jArrow T N).on_base Lifts.id _

lemma drop_play (x) : H.dropH T h (p.play N x) = p.play M x := by
  obtain ⟨x,rfl⟩ := (p.input N).surj x
  rw [play_toR, dropH_eq, Palette.Arrow.on_base]
  have e : H.toR M P.n (H.shrinkB h P.n x) = H.toR N P.n x := by
    rw [shrinkB, H.toR_pull, H.pullR_id]
    rfl
  rw [← e, play_toR]
  rfl

lemma drop_polynomial (U : Submodule ℂ (P.DvsC Y)) (x) :
    H.dropH T h (p.polynomial N U x) = p.polynomial M U x := by
  exact Poly.generated
    (((H.dropH T h).toAlgHom.comp (p.polynomial N U).toAlgHom).equalizer
      (p.polynomial M U).toAlgHom)
    (fun r => by
      change H.dropH T h (p.polynomial N U (Poly.C _ _ r)) = p.polynomial M U _
      rw [polynomial_C, polynomial_C, p.drop_play])
    (fun u => by
      change H.dropH T h (p.polynomial N U (Poly.X _ u)) = p.polynomial M U _
      rw [polynomial_X, polynomial_X, drop_c₁]) x

end Prepared
end OAI.NumberTheory.Langlands.Harmonic
