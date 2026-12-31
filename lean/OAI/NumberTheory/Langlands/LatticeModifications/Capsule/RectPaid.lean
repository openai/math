module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Rectangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CouponFilm

/-!
# Paying on rectangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands

open scoped Ac
open Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : I → Type*}
  {x : Capsule C X} {y : Capsule C Y} {z : Capsule C Z}
  {S : Set (Σ i, X i)} {T : Set (Σ i, Y i)} {R : Set (Σ i, Z i)}
  {e : Aerial.Pairing x.aerial y.aerial z.aerial}
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {hx : x.Valid U} {hy : y.Valid U} {v : Viewport U}
  {h : ℝ} {a : x.aerial.Pic v} {b : y.aerial.Pic v}

omit [Serre.Available.{u}] [∀ i, Subsingleton (Eval (C i))] in
lemma PairCut.item {i a b c} (p : PairCut e i a b c)
    (hh : 0 ≤ h) (hw : v.width i * h ≤ v.W i) :
    enamel (e.iso i) (v.width i * h) (x.item v i a h) (y.item v i b h) =
      z.item v i c h := by
  refine (enamel_tail (e.iso i) (mul_nonneg (v.width_pos _).le hh) hw le_rfl le_rfl
    (x.cut i a) (y.cut i b)).trans ?_
  rw [add_sub_cancel_right]
  exact congrArg (genTail _ _) p

abbrev Polisher (x : Capsule C X) (y : Capsule C Y) (z : Capsule C Z) :=
  ∀ i, IsoA (x.bundle i ⊗ₒ y.bundle i) (z.bundle i)

structure Splits (x : Capsule C X) (y : Capsule C Y) (z : Capsule C Z)
    (U : UFrame I) (isoG : Polisher x y z)
    (S : Set (Σ i, X i)) (T : Set (Σ i, Y i)) (R : Set (Σ i, Z i)) : Prop where
  mass : ∀ᶠ i in U.f, z.mass i = x.mass i * y.mass i
  split : ∀ᶠ i in U.f, ∀ c, (⟨i, c⟩ : Σ i, Z i) ∈ R →
    ∃ j g, (⟨i, j⟩ : Σ i, X i) ∈ S ∧ (⟨i, g⟩ : Σ i, Y i) ∈ T ∧
      ((gen (C i)).iso (isoG i)).sub ((x.cut i j).tensor (y.cut i g)) = z.cut i c

omit [Serre.Available] in
lemma Splits.snug {isoG : Polisher x y z}
    (sp : Splits x y z U isoG S T R)
    (hx : x.Valid U) (hy : y.Valid U) (hh : 0 ≤ h) {p q i₁ i₂}
    (rp : x.aerial.Rated v h i₁ p) (rq : y.aerial.Rated v h i₂ q)
    (ap : x.Snug v S h p) (bq : y.Snug v T h q) :
    z.Snug v R h (fun i => enamel (isoG i) (v.width i * h) (p i) (q i)) := by
  obtain ⟨k, hk, xk⟩ := hx.ticket v hh
  obtain ⟨l, hl, yl⟩ := hy.ticket v hh
  intro ε he
  let δ := ε / (l+k)
  have d : 0 < δ := div_pos he (add_pos hl hk)
  filter_upwards [ap _ d, bq _ d, xk, yl, rp, rq, v.wide h, sp.mass, sp.split]
    with i ap bq xk yl rp rq hw hm hs c hc
  obtain ⟨j, g, hj, hg, heq⟩ := hs c hc
  have e : enamel (isoG i) (v.width i*h) (x.item v i j h) (y.item v i g h) = z.item v i c h := by
    refine (enamel_tail _ (mul_nonneg (v.width_pos _).le hh) hw le_rfl le_rfl
      (x.cut i j) (y.cut i g)).trans ?_
    rw [add_sub_cancel_right]
    exact congrArg (genTail _ _) heq
  rw [← e, hm]
  specialize xk j _ le_rfl
  specialize yl g _ le_rfl
  refine (gap_enamel _ (v.W_pos i).le xk.killed yl.killed rp.killed rq.killed).trans ?_
  refine (add_le_add
    (mul_le_mul (ap j hj) yl.le (rate_nonneg _) (mul_nonneg d.le
      (mul_nonneg (v.width_pos i).le (x.mass_pos i).le)))
    (mul_le_mul xk.le (bq g hg) (gap_nonneg ..) (mul_nonneg hk.le (x.mass_pos i).le))).trans_eq ?_
  rw [show ε = δ * (l+k) from (div_mul_cancel₀ _ (add_pos hl hk).ne').symm]
  ring

lemma Rectangle.paid [U.CI] (Rct : Rectangle x y z U e S T R) (hz : z.Valid U)
    (hh : 0 ≤ h)
    (ha : x.aerial.Film v h a) (pa : x.Supplied hx v S h a)
    (hb : y.aerial.Film v h b) (pb : y.Supplied hy v T h b) :
    z.Supplied hz v R h (e.cross v h a b) := by
  obtain ⟨p, _, rp, α, ap⟩ := pa.snug hh ha
  obtain ⟨q, _, rq, β, bq⟩ := pb.snug hh hb
  refine Snug.paid ?_ hz (e.shows_raw rp rq α β)
  exact Splits.snug (isoG := e.iso) ⟨Rct.mass, Rct.split⟩ hx hy hh rp rq ap bq

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
