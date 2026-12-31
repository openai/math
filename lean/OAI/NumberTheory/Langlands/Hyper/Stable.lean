module

public import OAI.NumberTheory.Langlands.Hyper.Through
public import OAI.NumberTheory.Langlands.Hyper.Internal

/-!
# Stabilization in hypercohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] [CharZero k]

lemma Grade.Through.comm
    {V W V' W' : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    [AddCommGroup V'] [AddCommGroup W'] [Module k V'] [Module k W']
    {a : Grade k V} {b : Grade k W} {a' : Grade k V'} {b' : Grade k W'}
    {n : ℤ} {f : V →ₗ[k] W} {f' : V' →ₗ[k] W'}
    (t : a.Through b n f) (t' : a'.Through b' n f')
    {v : V →ₗ[k] V'} {w : W →ₗ[k] W'}
    (hv : a.Degree a' 0 v) (hw : b.Degree b' 0 w)
    (e : ∀ x, w (f x) = f' (v x)) (y) :
    v (t.back y) = t'.back (w y) := by
  induction y using b.induction with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | homog i y hy =>
    by_cases hi : i ≤ n
    · obtain ⟨_,hx,rfl⟩ := t.epi hi hy
      rw [t.back_left hi hx, e, t'.back_left hi (hv.pres hx)]
    · rw [t.back_zero hi hy, t'.back_zero hi (hw.pres hy), map_zero]

open CategoryTheory
variable {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C} {n i : ℤ}
  {V W : Coeff k C}

namespace Internal

def Through (a : Internal V) (b : Internal W) (n : ℤ) (f : Cycle V W 0) : Prop :=
  ∀ X, (a.gr X).Through (b.gr X) n (f.app X)

variable {a : Internal V} {b : Internal W}

lemma post_weight {x : H J L V} (hx : a.Weight i x) (f g : Cycle V W 0)
    (e : ∀ X y, (a.gr X).Homog i y → f.app X y = g.app X y) :
    H.post f x = H.post g x := by
  have he : f.comp (a.proj i) = g.comp (a.proj i) :=
    Cycle.ext fun X y => e X _ ((a.gr X).homog_proj i y)
  rw [← hx.proj, H.post_post, H.post_post, he]

lemma weight_zero (ha : ∀ X, ∀ y, (a.gr X).Homog i y → y = 0)
    {x : H J L V} (hx : a.Weight i x) : x = 0 := by
  have e := post_weight hx (Cycle.id V) 0 (fun X y hy => ha X y hy)
  have h : H.post (J := J) (L := L) (0 : Cycle V V 0) = 0 := by
    simpa using H.post_smul (J := J) (L := L) (Cycle.id V) 0
  simpa only [h, H.post_id, LinearMap.zero_apply] using e

namespace Through
variable {f : Cycle V W 0} (t : a.Through b n f)

include t

omit [CharZero k] in
lemma pres : a.Pres b f := fun X => (t X).degree

def back : Cycle W V 0 :=
  .mk (fun X => (t X).back)
    (fun u => (t _).comm (t _) (a.res u) (b.res u) (f.natural u))
    (fun X => Grade.degree_zero_iff.mpr fun z =>
      (t X).comm (t X) (a.spin X z) (b.spin X z) ((f.degree X).eq z))
    (fun X => (t X).comm (t X) (a.d X) (b.d X) (f.comm X))

lemma pres_back : b.Pres a t.back := fun X => (t X).back_degree

lemma left (hi : i ≤ n) {x : H J L V} (hx : a.Weight i x) :
    H.post t.back (H.post f x) = x := by
  rw [H.post_post]
  exact (post_weight hx (t.back.comp f) (Cycle.id V) (fun X _ hy => (t X).back_left hi hy)).trans
    (H.post_id x)

lemma right (hi : i ≤ n) {y : H J L W} (hy : b.Weight i y) :
    H.post f (H.post t.back y) = y := by
  rw [H.post_post]
  exact (post_weight hy (f.comp t.back) (Cycle.id W) (fun X _ hy => (t X).back_right hi hy)).trans
    (H.post_id y)

/-- Isomorphism in range, in every cohomological degree. -/
theorem bij (hi : i ≤ n) :
    Set.BijOn (H.post (J := J) (L := L) f)
      {x | a.Weight i x} {y | b.Weight i y} :=
  ⟨fun _ hx => t.pres.weight hx,
    fun _ hx _ hy h => (t.left hi hx).symm.trans ((congrArg _ h).trans (t.left hi hy)),
    fun _ hy => ⟨_, t.pres_back.weight hy, t.right hi hy⟩⟩

lemma diag_bij (hi : i ≤ n) :
    Set.BijOn (H.post (J := J) (L := L) f)
      {x | a.Diag x ∧ (H.gr J L V).Homog i x}
      {y | b.Diag y ∧ (H.gr J L W).Homog i y} :=
  ⟨fun _ hx => ⟨t.pres.diag hx.1, (H.degree_post f).pres hx.2⟩,
    fun _ hx _ hy => (t.bij hi).2.1 ((a.diag_iff hx.2).mp hx.1)
      ((a.diag_iff hy.2).mp hy.1),
    fun _ hy => ⟨_, ⟨t.pres_back.diag hy.1, (H.degree_post _).pres hy.2⟩,
      t.right hi ((b.diag_iff hy.2).mp hy.1)⟩⟩

end Through
end Internal

theorem RingH.stable {S S' : CDGA k C} {d : InternalAlg S} {d' : InternalAlg S'}
    (f : S.Hom S') (t : d.Through d'.toInternal n f.cycle) (hi : i ≤ n) :
    Set.BijOn (post f)
      {x | x ∈ d.diagonal J ∧ (signed J S).Homog i x}
      {x | x ∈ d'.diagonal J ∧ (signed J S').Homog i x} :=
  t.diag_bij (J := J) (L := scalars k C) hi

end OAI.NumberTheory.Langlands.Hyper
