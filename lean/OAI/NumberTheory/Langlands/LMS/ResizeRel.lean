module

public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
import OAI.NumberTheory.Langlands.LMS.Rel
import OAI.NumberTheory.Langlands.LMS.ResizeExists
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Resize from dense paired points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {S T U : LMS C}

/-- Paired dense points determining a based resize. -/
structure ResizeRel (S T : LMS C) (c : ℝ) where
  has {A} : S A → T A → Prop
  pos : 0 < c
  rk_rel {A} {x : S A} {y} : has x y → rk y = c * rk x
  inf {A} {x z : S A} {y w} : has x y → has z w → has (x ⊓ z) (y ⊓ w)
  left (A) : Dense {x : S A | ∃ y, has x y}
  right (A) : Dense {y : T A | ∃ x, has x y}
  zero (A) : has (0 : S A) 0
  shift {A} {x : S A} {y} : has x y → ∀ t, has (shift x t) (shift y (c*t))
  act {A B} {x : S A} {y} : has x y → ∀ e : A.Iso B, has (S.act e x) (T.act e y)
  sum {A B} {x : S A} {y} {z : S B} {w} : has x y → has z w →
    ∀ h, has (S.sum h x z) (T.sum h y w)
  mul {A B} {x : S A} {y} {z : S B} {w} : has x y → has z w → has (S.mul x z) (T.mul y w)

variable {c : ℝ}

private lemma rel_metric (F : Rel S T)
    (rk' : ∀ {A} {x : S A} {y}, F.has x y → rk x = rk y)
    (meet : ∀ {A} {x z : S A} {y w}, F.has x y → F.has z w → F.has (x ⊓ z) (y ⊓ w)) :
    F.Isometric := by
  have sq {A} {x z : S A} {y w} (p : F.has x y) (q : F.has z w) :
      sqGap x z = sqGap y w := by
    unfold sqGap
    have : (fun t => gap x (shift z t)) = fun t => gap y (shift w t) := by
      ext t
      rw [gap, gap, rk' p, rk' (meet p (F.shift q t))]
    rw [this]
  intro A x z y w p q
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [BTMetric.dist_sq, BTMetric.dist_sq, sq p q, sq q p]

theorem ResizeRel.exists_resize (P : ResizeRel S T c) :
    ∃ f : Resize (0 : S.Section) c T, ∀ {A} {x : S A} {y}, P.has x y → f x = y := by
  obtain ⟨U, ⟨r⟩⟩ := resizeTheory.exists_resize (0 : S.Section) c P.pos
  have rz (A) : r (0 : S A) = 0 := r.map_center _
  let F : Rel U T := {
    has := fun x y => ∃ z, r z = x ∧ P.has z y
    zero := fun A => ⟨_, rz _, P.zero A⟩
    act := by rintro _ _ _ _ ⟨z, rfl, h⟩ e; exact ⟨_, r.map_act e z, P.act h e⟩
    shift := by
      rintro _ _ _ ⟨z, rfl, h⟩ t
      rw [← mul_div_cancel₀ t P.pos.ne']
      exact ⟨_, r.map_shift z _, P.shift h _⟩
    sum := by
      rintro _ _ _ _ _ _ ⟨z, rfl, h⟩ ⟨w, rfl, k⟩ g
      exact ⟨_, r.map_sum g z w, P.sum h k g⟩
    mul := by
      rintro _ _ _ _ _ _ ⟨z, rfl, h⟩ ⟨w, rfl, k⟩
      exact ⟨_, r.map_mul z w, P.mul h k⟩
  }
  have met : F.Isometric := by
    apply rel_metric
    · rintro A _ y ⟨x, rfl, h⟩
      rw [P.rk_rel h, r.rk_eq]
      change c * (rk x - rk (0 : S A)) = _
      rw [S.rk_zero, sub_zero]
    · rintro _ _ _ _ _ ⟨z, rfl, h⟩ ⟨w, rfl, k⟩
      exact ⟨_, r.map_inf z w, P.inf h k⟩
  have gen : U.Generates fun x => ∃ y, F.has x y := by
    intro V hv A x
    obtain ⟨x, rfl⟩ := r.surjective x
    have lip : LipschitzWith ⟨c, P.pos.le⟩ (r.toFun : S A → U A) :=
      LipschitzWith.of_dist_le_mul fun _ _ => (r.dist_eq _ _).le
    refine closure_minimal ?_ ((V.closed A).preimage lip.continuous) (P.left A x)
    rintro z ⟨y, h⟩
    exact hv ⟨y, z, rfl, h⟩
  obtain ⟨e, he⟩ := (met.embedding gen).exists
  have surj (A) : Function.Surjective (e.toFun : U A → T A) := by
    intro y
    refine closure_minimal ?_ (e.isometry A).isClosedEmbedding.isClosed_range (P.right A y)
    rintro w ⟨x, h⟩
    exact ⟨_, he ⟨x, rfl, h⟩⟩
  exact ⟨{
    toFun x := e (r x)
    pos := P.pos
    bijective A := Function.Bijective.comp ⟨(e.isometry A).injective, surj A⟩ (r.bijective A)
    dist_eq x y := by rw [e.dist_map, r.dist_eq]
    le_iff x y := by rw [e.map_le_map, r.le_iff]
    rk_eq x := by rw [e.rk_map, r.rk_eq]
    map_center A := by rw [r.map_center, e.map_zero]
    map_shift x t := by rw [r.map_shift, e.map_shift]
    map_act i x := by rw [r.map_act, e.map_act]
    map_sum g x y := by rw [r.map_sum, e.map_sum]
    map_mul x y := by rw [r.map_mul, e.map_mul]
  }, fun h => he ⟨_, rfl, h⟩⟩

end OAI.NumberTheory.Langlands.LMS
