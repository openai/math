module

public import OAI.NumberTheory.Langlands.Hyper.H
public import OAI.NumberTheory.Langlands.Hyper.Unit
import OAI.NumberTheory.Langlands.Hyper.Res.Ore

/-!
# Contravariance in the source
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {M N : Sys k C} {V W : Coeff k C} {m n : ℤ}

def Over (f : L.Hom M) (S : Res J L) (R : Res J M)
    (a : Cycle S.toCoeff R.toCoeff 0) : Prop :=
  ∀ X x, R.ε.app X (a.app X x) = f.app X (S.ε.app X x)

lemma exists_over [CharZero k] (f : L.Hom M) (R : Res J M) :
    ∃ S : Res J L, ∃ a, Over f S R a :=
  let ⟨_,_,_,h⟩ := Res.refine_lift (.trivial J L) R f
  ⟨_,_,h⟩

namespace H

variable [CharZero k]

lemma exists_pre (J : GrothendieckTopology C) (V : Coeff k C) (f : L.Hom M) :
    ∃ p : H J M V →ₗ[k] H J L V,
      ∀ (S : Res J L) (R : Res J M) a, Over f S R a →
      ∀ m (g : Cycle R.toCoeff V m), p (roof R g) = roof S (g.pre a) := by
  choose S b hb using (exists_over (J := J) f)
  let F (R : Res J M) (m) : Cycle R.toCoeff V m →ₗ[k] H J L V :=
    roof (S R) ∘ₗ Cycle.preLinear (b R)
  have val (T : Res J L) (R : Res J M) a (ha : Over f T R a)
      m (g : Cycle R.toCoeff V m) : F R m g = roof T (g.pre a) := by
    change roof (S R) (g.pre (b R)) = _
    obtain ⟨U,⟨c⟩,⟨d⟩⟩ := (S R).common T

    obtain ⟨_,e,he⟩ := U.refine_parallel_post R ((b R).pre c.hom) (a.pre d.hom)
      (fun X x => by
        simp only [Cycle.pre_app, LinearMap.comp_apply]
        rw [hb R, ha, c.over, d.over]) g
    rw [← roof_refine c, ← roof_refine d, ← sub_eq_zero, ← map_sub, ← roof_refine e]
    exact he.roof_zero
  refine ⟨lift F ?_, fun T R a ha m g => ?_⟩
  · intro R T c m g
    exact (val (S T) R (c.hom.pre (b T))
      (fun X x => (c.over X _).trans (hb T X x)) _ g).symm
  · erw [lift_roof]; exact val T R a ha m g

/-- Precomposition by a morphism of source presheaves. -/
def pre (f : L.Hom M) : H J M V →ₗ[k] H J L V :=
  (exists_pre J V f).choose

lemma pre_roof {f : L.Hom M} {S : Res J L} {R : Res J M} {a} (ha : Over f S R a)
    (g : Cycle R.toCoeff V m) :
    pre f (roof R g) = roof S (g.pre a) :=
  (exists_pre J V f).choose_spec _ _ _ ha m g

lemma pre_id (x : H J L V) : pre (.id _) x = x := by
  induction x using H.induction with
  | roof R m g =>
    have h : Over (.id _) R R (.id _) := fun _ _ => rfl
    exact pre_roof h g
  | add _ _ hx hy => rw [map_add, hx, hy]

lemma pre_pre (f : L.Hom M) (g : M.Hom N) (x : H J N V) :
    pre f (pre g x) = pre (g.pre f) x := by
  induction x using H.induction with
  | roof R m w =>
    obtain ⟨S,a,ha⟩ := exists_over g R
    obtain ⟨T,b,hb⟩ := exists_over f S
    have h : Over (g.pre f) T R (a.pre b) := fun _ _ => by
      simp only [Cycle.pre_app, LinearMap.comp_apply]
      rw [ha,hb]
    rw [pre_roof ha, pre_roof hb, pre_roof h]
    rfl
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]

lemma pre_post (f : L.Hom M) (g : Cycle V W m) (x : H J M V) :
    pre f (post g x) = post g (pre f x) := by
  induction x using H.induction with
  | roof R _ _ =>
    obtain ⟨S,a,ha⟩ := exists_over f R
    rw [post_roof, pre_roof ha, pre_roof ha, post_roof]; rfl
  | add _ _ hx hy => simp only [map_add, hx, hy]

lemma pre_add (f g : L.Hom M) (x : H J M V) : pre (f + g) x = pre f x + pre g x := by
  induction x using H.induction with
  | roof R m w =>
    obtain ⟨S,a,ha⟩ := exists_over f R
    obtain ⟨T,⟨t⟩,b,hb⟩ := S.refine_lift R g
    have ha' : Over f T R (a.pre t.hom) := fun _ _ => by
      rw [Cycle.pre_app, LinearMap.comp_apply, ha, t.over]
    have h : Over (f+g) T R (a.pre t.hom + b) := fun _ _ => by
      rw [Cycle.add_app, LinearMap.add_apply, map_add, ha', hb]
      rfl
    rw [pre_roof h, pre_roof ha', pre_roof (show Over g T R b from hb), ← map_add]
    congr 1
    ext; simp
  | add _ _ hx hy =>
    simp only [map_add, hx, hy]
    exact add_add_add_comm ..

lemma pre_smul (r : k) (f : L.Hom M) (x : H J M V) : pre (r • f) x = r • pre f x := by
  induction x using H.induction with
  | roof R m w =>
    obtain ⟨S,a,ha⟩ := exists_over f R
    have h : Over (r • f) S R (r • a) := fun _ _ => by
      rw [Cycle.smul_app, LinearMap.smul_apply, map_smul, ha]; rfl
    rw [pre_roof h, pre_roof ha, ← map_smul]
    congr 1
    ext; simp
  | add _ _ hx hy => simp only [map_add, hx, hy, smul_add]

lemma degree_pre (f : L.Hom M) : (gr J M V).Degree (gr J L V) 0 (pre f) := by
  apply Grade.degree_zero_iff.mpr
  intro t x
  induction x using H.induction with
  | roof R _ g =>
    obtain ⟨S,a,ha⟩ := exists_over f R
    rw [pre_roof ha, homog_roof R g, homog_roof S (g.pre a), map_smul, pre_roof ha]
  | add _ _ hx hy => simp only [map_add, hx, hy]

end H

end OAI.NumberTheory.Langlands.Hyper
