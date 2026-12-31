module

import OAI.NumberTheory.Langlands.WireSys.Estimates
import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-!
# Seeing cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama

open scoped Ac
open Filter Topology

variable {C : Ac.{0}} [Tensor C]
  {S T : Scope C} {ι Ω : Type} {X Y Z : C}
  {P : Panorama S T ι Ω}

lemma system_mass (P : Panorama S T ι Ω) (X : C) :
    P.system.mass X = T.sys.mass X :=
  tendsto_nhds_unique (P.Q.tendsto_mass X) tendsto_const_nhds

lemma mass (P : Panorama S T ι Ω) (X : C) :
    S.sys.mass X = T.sys.mass X :=
  ((P.e P.inhabited.some).mass_eq X).trans (P.system_mass X)

lemma top (P : Panorama S T ι Ω) (X : C) :
    P.Sees (⊤ : S.Cut X) (fun _ => ⊤) := fun _ => by simp

lemma bot (P : Panorama S T ι Ω) (X : C) :
    P.Sees (⊥ : S.Cut X) (fun _ => ⊥) := fun _ => by simp

namespace Sees
variable {x x' : S.Cut X} {y y' : Ω → T.Cut X}

lemma congr (h : P.Sees x y) (k : P.Often fun w => y w = y' w) :
    P.Sees x y' := fun i => (h i).trans (P.Q.cls_congr (k i))

lemma eq (h : P.Sees x y) (k : P.Sees x' y) : x = x' :=
  let i := P.inhabited.some
  (P.e i).injective ((h i).trans (k i).symm)

lemma sup (h : P.Sees x y) (k : P.Sees x' y') :
    P.Sees (x ⊔ x') (fun w => y w ⊔ y' w) := fun i => by
  rw [(P.e i).app_sup, h, k, P.Q.cls_sup]

lemma inf (h : P.Sees x y) (k : P.Sees x' y') :
    P.Sees (x ⊓ x') (fun w => y w ⊓ y' w) := fun i => by
  rw [(P.e i).app_inf, h, k, P.Q.cls_inf]

lemma map (h : P.Sees x y) (f : Mor X Y) :
    P.Sees (S.sys.map f x) (fun w => T.sys.map f (y w)) := fun i => by
  rw [(P.e i).app_map, h, P.Q.cls_map]

lemma pre (h : P.Sees x y) (f : Mor Y X) :
    P.Sees (S.sys.pre f x) (fun w => T.sys.pre f (y w)) := fun i => by
  rw [(P.e i).app_pre, h, P.Q.cls_pre]

lemma cyl (h : P.Sees x y) (Y : C) :
    P.Sees (S.sys.ten.cyl Y x) (fun w => T.sys.ten.cyl Y (y w)) := fun i => by
  rw [(P.e i).app_cyl, h, P.Q.cls_cyl]

lemma rank (h : P.Sees x y) (i) :
    Tendsto (fun m => rk (y (P.z i m))) P.U.f (𝓝 (rk x)) := by
  rw [← (P.e i).rk_app, h]
  exact P.Q.tendsto_rk _

lemma of_cyl (h : P.Sees (S.sys.ten.cyl Y x) (fun w => T.sys.ten.cyl Y (y w)))
    (pos : 0 < T.sys.mass Y) :
    P.Sees x y := by
  intro i
  have k := h i
  rw [(P.e i).app_cyl, P.Q.cls_cyl] at k
  rw [← dist_eq_zero]
  apply (mul_eq_zero.mp _).resolve_right pos.ne'
  rw [← P.system_mass, ← P.system.dist_cyl, k, dist_self]

lemma descend [S.sys.Attained] {p : S.Cut (X ⊗ₒ Y)}
    (h : P.Sees p (fun w => T.sys.ten.cyl Y (y w))) (pos : 0 < T.sys.mass Y) :
    ∃ x, P.Sees x y := by
  have k : S.sys.ten.cyl12 Y p = S.sys.ten.cyl13 Y p := by
    let i := P.inhabited.some
    apply (P.e i).injective
    unfold TensorPP.cyl13 TensorPP.cyl12
    rw [(P.e i).app_map, (P.e i).app_map, (P.e i).app_map, (P.e i).app_cyl, h,
      P.Q.cls_cyl, P.system.ten.cyl_assoc, P.system.ten.cyl_iso]
  obtain ⟨x,rfl⟩ := S.sys.descend_eq (by rwa [P.mass]) k
  exact ⟨x,h.of_cyl pos⟩

lemma limit [S.sys.Attained] {p : ℕ → S.Cut X} {q : ℕ → Ω → T.Cut X}
    (h : ∀ n, P.Sees (p n) (q n))
    (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w, dist (q n w) (y w) < ε) :
    ∃ x, P.Sees x y := by
  have HE (i) : IsClosedEmbedding (fun a : S.Cut X => P.e i a) :=
    (isometry_iff_dist_eq.mpr (P.e i).dist_app).isClosedEmbedding
  have hm (i) :
      Tendsto (fun n => P.e i (p n)) atTop (𝓝 (P.Q.cls (fun m => y (P.z i m)))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    refine (k _ (half_pos he)).mono fun n hk => ?_
    rw [h n i]
    exact lt_of_le_of_lt
      (le_of_tendsto (P.Q.tendsto_dist ..) (Eventually.of_forall fun _ => (hk _).le))
      (half_lt_self he)
  let i := P.inhabited.some
  obtain ⟨x,hx⟩ := (HE i).isClosed_range.mem_of_tendsto (hm i)
    (Eventually.of_forall fun n => ⟨_,rfl⟩)
  have hlim : Tendsto p atTop (𝓝 x) := by
    dsimp only at hx
    rw [(HE i).tendsto_nhds_iff, hx]; exact hm i
  exact ⟨x,fun j => tendsto_nhds_unique ((HE j).tendsto_nhds_iff.mp hlim) (hm j)⟩

end Sees

end OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama
