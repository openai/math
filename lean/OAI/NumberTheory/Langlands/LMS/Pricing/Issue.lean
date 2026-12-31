module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Criterion
public import OAI.NumberTheory.Langlands.LMS.Pricing.Joint
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Producing Height, Max and Sync APIs

Here we finish the pricing block, assuming structural laws about local
metric systems (not about heights/pricing). In particular,
`Tilt` is a form of the grading-by-large-shift formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {A B : Row C} {S T : LMS C}

/-- A fixed isomorphism giving shear links in cone systems. -/
def Tilt (C : Ac) [Tensor C] [Rows C] : Prop :=
  ∀ A : Row C, ∃ e,
    (∀ (L : LMS C) (z : L A), L.act e (L.sum .rfl z z) = L.sum .rfl z z) ∧
    ∀ (G : LMS C) [G.Cone] (a b : G A),
      Link .rfl (G.act e (G.sum .rfl a b)) (G.sum .rfl (a ⊔ b) (a ⊓ b))

theorem Tilt.shear (t : Tilt C) (G : LMS C) [G.Cone] : ShearLink G := by
  intro A a b
  obtain ⟨e, diag, link⟩ := t A
  exact ⟨e, link G a b, diag⟩

private theorem pair_sum (h : A.Same B) (x x' : S A) (y y' : S B) :
    h.sum.dim * pairing (S.sum h x y) (S.sum h x' y') =
      A.dim * pairing x x' + B.dim * pairing y y' := by
  unfold pairing
  rw [← S.sum_zero_zero h, ← mul_div_assoc, mul_sub, mul_add,
    S.dist_sum_sq, S.dist_sum_sq, S.dist_sum_sq]
  ring

theorem pair_tick (h : A.Same B) (x : S A) (y : S B) (r : ℝ) :
    h.sum.dim * pairing (S.sum h x y) (tick h r) = A.dim * (r * rk x) := by
  rw [tick, pair_sum, scalar_plus]
  simp [pairing]

namespace Joint

variable [S.Cone] [T.Cone] (t : Tilt C) {F : S.Rel T} (hf : Complete F)
include t hf

private theorem sup_test {x x' : S A} {y y' : T A}
    (hx : F.has x y) (hy : F.has x' y') : rk (x ⊔ x') = rk (y ⊔ y') := by
  obtain ⟨e, _, link⟩ := t A
  have q : pairing (S.act e (S.sum .rfl x x')) (tick .rfl (-1)) =
      pairing (T.act e (T.sum .rfl y y')) (tick .rfl (-1)) := by
    unfold tick
    have z := hf (F.act (F.sum hx hy .rfl) e)
      (.sum .rfl ((Test.zero A).shift (-1)) (.zero A))
    simpa only [Test.eval] using z
  rw [(link S x x').pair, (link T y y').pair] at q
  have := congrArg ((Row.Same.refl A).sum.dim * ·) q
  simp only [pair_tick] at this
  simpa only [neg_one_mul, neg_inj] using (mul_left_cancel₀ A.dim_ne_zero this)

private theorem gap_test {x x' : S A} {y y' : T A}
    (hx : F.has x y) (hy : F.has x' y') : gap x x' = gap y y' := by
  have hr := sup_test t hf hy hy
  simp only [sup_idem] at hr
  rw [gap_eq, gap_eq, sup_test t hf hx hy, hr]

theorem isometric : F.Isometric := by
  intro A x x' y y' hx hy
  rw [dist_eq_d₂, dist_eq_d₂]
  simp only [d₂, fun s => gap_test t hf hx (F.shift hy s), fun s => gap_test t hf hy (F.shift hx s)]

end Joint

open Height

/-- Lower layers common to Max and Sync. -/
structure Lever (C : Ac) [Tensor C] [Rows C] : Prop where
  geom (P : LMS C) : Geometry P
  cov (P : LMS C) : CovAdd P

theorem issue_sync [HaveBinary.{u}]
    (lever : ∀ (C : Ac.{u}) [Tensor C] [Rows C], Lever C)
    (tilt : ∀ (C : Ac.{u}) [Tensor C] [Rows C], Tilt C) : HaveSync.{u} := by
  constructor
  intro C _ _ S T _ _ p h
  obtain ⟨F, hf, he⟩ := Joint.extends_complete (lever C).geom ((lever C).cov S) ((lever C).cov T) h
  exact ⟨F, Joint.isometric (tilt C) hf, he⟩

variable [JTheory.{u}]

theorem issue_height
    (torque : ∀ (C : Ac.{u}) [Tensor C] [Rows C], TorqueLaws C)
    (curve : ∀ (C : Ac.{u}) [Tensor C] [Rows C] (G : LMS C) [G.Cone], CurveLaw G) :
    HaveHeight.{u,v} := by
  constructor
  · intro C _ _ I n G _ _ L R H
    exact H.build_laws (curve C G)
  · intro C _ _ I n G _ _ L R H
    let := torque C
    exact H.regular_of_empty

structure Base (C : Ac) [Tensor C] [Rows C] : Prop where
  lever : Lever C
  tilt : Tilt C
  torque : TorqueLaws C
  curve (G : LMS C) [G.Cone] : CurveLaw G
  push (G : LMS C) [G.Cone] : PushLaws G
  flow {G L : LMS C} [G.Cone] (R : G.Solar L) : R.FlowLaws

theorem Base.success (b : Base C) {I : Type v} {G : LMS C} [G.Cone] [G.Pure]
    [Geometry G] [PushLaws G] (D : Desk G I) (M : D.range.Model) : D.Success M :=
  D.success M (D.criterion (b.flow _) (fun _ => b.flow _)) (b.tilt.shear G) (b.curve G)

theorem issue_max
    (base : ∀ (C : Ac.{u}) [Tensor C] [Rows C], Base C) : HaveMax.{u,v} := by
  constructor
  · intro C _ _ I G _ _ n hn L R q p s hq
    let b := base C
    let := b.lever.geom G
    let := b.push G
    let := b.torque
    let D : Desk G I := ⟨n, hn, L, R, p, s, hq.cases⟩
    exact D.finish (q := q) (b.success D) hq
  · intro C _ _ I G _ _ n hn L R q hq
    let b := base C
    let := b.lever.geom G
    let := b.push G
    let := b.torque
    let D : Desk G I := ⟨n, hn, L, R, 0, ∅, .inl rfl⟩
    exact D.finish_neutral (q := q) (b.success D) rfl hq

end OAI.NumberTheory.Langlands.LMS.Pricing
