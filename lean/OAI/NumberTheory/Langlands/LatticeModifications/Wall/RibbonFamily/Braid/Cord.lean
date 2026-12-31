module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
import OAI.NumberTheory.Langlands.AG.Ideal
import OAI.NumberTheory.Langlands.AG.QIdeal.Ops

/-!
# Tie the ordinary ideal to the trait

Add the first p-th root of the trait scalar. Where this root is zero, even
on nonreduced rings, the **ordinary** inputs at the thinnest nudge are zero.
This gives exact stability under the nudge.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid
open _root_.CategoryTheory AG Space Shape
open scoped Ideal.Quotient

variable {R : Roster} {S : Shape R} (O : Layer S) {A : R.Alg}

private def cord : QIdeal O.space where
  val {A} x := Ideal.span {core.proj R.p A (R.margin 0 (O.t.app x))}
  naturality f x := by
    erw [Ideal.map_span,Set.image_singleton,O.t.naturality,← Ground.map_margin]
    congr 2
    exact ConcreteCategory.congr_hom (core.map_proj R.p f) _

private lemma cord_fg : (cord O).FG :=
  fun _ _ => Submodule.fg_span_singleton _

private lemma cord_zeros :
    (cord O).vanishing = (O.param 0).sec.zeroSet := by
  ext p
  cases p with
  | point A x p =>
    rw [QIdeal.mem_vanishing, Parameter.point_zeroSet]
    change Ideal.span {_} ≤ _ ↔ core.proj R.p A (O.t.app x) ∈ _
    rw [Ideal.span_singleton_le_iff_mem]
    have hn : R.p ^ (0+1) ≠ 0 := pow_ne_zero _ (Fact.out : R.p.Prime).ne_zero
    rw [← p.isPrime.pow_mem_iff_mem _ (Nat.pos_of_ne_zero hn)]
    erw [← map_pow (core.proj R.p A).hom,Ground.margin_pow]

private lemma flat_input (t : R.Coord A) (h : core.proj R.p A (R.margin 0 t) = 0)
    (e : S.inputs A) (i : S.Panel) :
    core.proj R.p A ((0 : Trait S).nudge (fun _ => some 1) 0 t e i) = 0 := by
  have z : (0 : Trait S).input.app t i = 0 :=
    congrFun (Trait.zero_eval (S := S) (A := R.Coord A) t) i
  rw [Trait.nudge,z,zero_add,Ground.relaxed]
  change (core.proj R.p A).hom _ = _
  change (core.proj R.p A).hom _ = _ at h
  rw [map_mul,map_pow,h]
  have n : R.p ^ (0+1) * (1 : ℕ+) - 1 ≠ 0 := by
    simpa using (Nat.sub_pos_of_lt (Fact.out : R.p.Prime).one_lt).ne'
  rw [zero_pow n,zero_mul]

private def flick (x : O.space A) (e : S.inputs A) :=
  (0 : Trait S).nudge (fun _ => some 1) 0 (O.t.app x) e

private lemma equal (I : QIdeal O.space)
    (H : ∀ {A} (x : O.space A) e q a ha hq, q = flick O x e → I.val x = ⊥ →
      I.val (O.lift q a x ha hq) = ⊥) :
    ∀ {A} (x : O.space A) e q a ha hq, q = flick O x e →
      I.val (O.lift q a x ha hq) = I.val x := by
  have h {A} (x : O.space A) (e) (q a ha hq) (eq : q = flick O x e) :
      I.val (O.lift q a x ha hq) ≤ I.val x := by
    let f : A ⟶ CommAlgCat.of _ (A ⧸ I.val x) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ _ _)
    have crit z : I.val z ≤ I.val x ↔ I.val (O.space.map f z) = ⊥ := by
      rw [I.naturality,Ideal.map_eq_bot_iff_le_ker]
      rw [show RingHom.ker f.hom = I.val x by ext; exact Ideal.Quotient.eq_zero_iff_mem]
    rw [crit, O.map_lift]
    refine H _ (S.inputs.map f e) _ _ _ _ ?_ ((crit _).mp le_rfl)
    erw [eq,flick,Trait.map_nudge,flick,O.t.naturality]
  intro A x e q a ha hq eq
  refine le_antisymm (h x e _ _ _ _ eq) ?_
  let y := O.lift q a x ha hq
  have ht : O.t.app y = O.t.app x := O.t_lift ..
  have h' := h y e q _ ha.inv (by rwa [ht]) (by rw [flick,ht]; exact eq)
  unfold y at h'
  rw [← O.lift_mul] at h'
  have one := (O.lift_congr (q := q) (x := x)
    (ha := ha.inv.mul ha) (hq := hq) rfl (inv_mul_cancel a) rfl).trans (O.lift_one q x hq)
  rwa [one] at h'

public theorem tariff
    (f : O.space ⟶ S.atlas O.level ×ₛ S.atlas O.level)
    (hf : ∀ {A} (x : O.space A) q a ha hq,
      f.app (O.lift q a x ha hq) = ((f.app x).1, Actor.Fits.act ha (f.app x).2))
    (Z : Set (S.atlas O.level ×ₛ S.atlas O.level).Pt)
    (hc : IsClosed Z) (hs : Tulip S O.level Z) :
    ∃ I : QIdeal O.space, I.FG ∧
      I.vanishing = (O.param 0).sec.zeroSet ∩ ptMap f ⁻¹' Z ∧
      ∀ {A} (x : O.space A) e q a ha hq,
        q = (0 : Trait S).nudge (fun _ => some 1) 0 (O.t.app x) e →
        I.val (O.lift q a x ha hq) = I.val x := by
  obtain ⟨J,fg,rfl,h⟩ := tulip_cut S O.level Z hc hs
  refine ⟨cord O ⊔ J.pull f, (cord_fg O).sup (fg.pull f),?_,equal O _ ?_⟩
  · rw [← cord_zeros,← QIdeal.vanishing_pull]
    ext p
    cases p
    rw [Set.mem_inter_iff,QIdeal.mem_vanishing,QIdeal.val_sup,sup_le_iff]
    rfl
  · rintro A x e q a ha hq rfl
    rw [QIdeal.val_sup,QIdeal.val_sup,J.val_pull,J.val_pull,hf,
      sup_eq_bot_iff,sup_eq_bot_iff]
    rintro ⟨c,j⟩
    exact ⟨by simpa [cord] using c,
      h _ _ _ ha (flat_input _ (Ideal.span_singleton_eq_bot.mp c) e) j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid
