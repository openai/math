module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Rig.Test
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Redeem

/-!
# Reading rules for polynomial transfer

Once both slots give difference readings with enhancement, we can
swap the slit reading from the field monomial to the polynomial
monomial, then pay to restore the slit and redeem the bonus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set Filter Topology Bose Tensor

set_option autoImplicit false

namespace Stencil.Rig

variable {J : Job} {P : Stencil J} (g : Rig P)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {b : ℝ} {s : Spot} {p : Price Space K} {τ : Tariff K}
  {w : Back Space K A} (H : ReadLaw p τ b w)
  {x : Sheet Space A}

include H

lemma book_read (hs : J.Fit s) (y : A) :
    Reads p b w (g.book b s y) y (g.poly s) := by
  rw [g.book_eq]
  have h := H.sup' (Finset.univ_nonempty (α := g.Leg s)) (fun i hi =>
    Reads.of_mem (x := fun j => tap b (g.coupon s j) y) hi (H.tap_read _ _))
  refine H.mono h (g.convex_poly hs).isPL fun z => ?_
  obtain ⟨i,hi⟩ := g.le_coupon hs z
  exact hi.trans (Finset.le_sup' (fun j => aff (g.coupon s j) z) (Finset.mem_univ i))

lemma product_reserve {l r : A} (hl : Reads p b w x l (g.poly J.left))
    (hr : Reads p b w x r (g.poly J.right)) :
    Reads p b w x (l * r ^ J.m) g.reserve := by
  rw [← repeat_prod]
  refine H.prod ?_ (g.convex_shield _).isPL g.supply_reserve
  intro i; cases i; exact hl; exact hr


private lemma drift {l r : J.Factor → A}
    (hl : ∀ i, Reads p b w x (l i) (g.load (J.factor i) 0))
    (hr : ∀ i, Reads p b w x (r i) (g.load (J.factor i) 0))
    (hd : ∀ i, Reads p b w x (l i-r i) (g.load (J.factor i) J.T)) :
    Reads p b w x ((∏ i, l i) - ∏ i, r i) g.roof := by
  classical
  let f (s : Finset J.Factor) (i) := if i ∈ s then l i else r i
  have pl := g.pl_roof
  suffices ∀ s, Reads p b w x ((∏ i, f s i) - ∏ i, r i) g.roof by
    simpa [f] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [f] using H.zero x pl

  | @insert i s hi ih =>
    rw [← sub_add_sub_cancel (∏ j, f (insert i s) j) (∏ j, f s j)]
    refine H.add' ?_ ih
    let d j := if j = i then l j - r j else f s j
    have eq : (∏ j, f (insert i s) j) - (∏ j, f s j) = ∏ j, d j := by
      have a : ∏ j ∈ Finset.univ.erase i, f (insert i s) j = ∏ j ∈ Finset.univ.erase i, f s j :=
        Finset.prod_congr rfl (fun j hj => by simp [f,(Finset.mem_erase.mp hj).1])
      have b : ∏ j ∈ Finset.univ.erase i, d j = ∏ j ∈ Finset.univ.erase i, f s j :=
        Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1)
      rw [← Finset.mul_prod_erase _ (f (insert i s)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (f s) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ d (Finset.mem_univ i), a,b, ← sub_mul]
      simp [d,f,hi]
    rw [eq]
    refine H.prod ?_ pl (g.supply_roof i)
    intro j
    by_cases h : j = i
    · simpa [d,Job.extra,h] using hd i
    by_cases k : j ∈ s
    · simpa [d,f,Job.extra,h,k] using hl j
    · simpa [d,f,Job.extra,h,k] using hr j


/-- Exposure provided by an enhanced slot pair. -/
structure Team (p : Price Space K) (b : ℝ) (w : Back Space K A)
    (x : Sheet Space A) (s) (u v : A) : Prop where
  field : Reads p b w x u (g.load s 0)
  poly : Reads p b w x v (g.poly s)
  delta : Reads p b w x (u-v) (g.load s J.T)

variable {g}

lemma Team.load_poly {u v} (t : g.Team p b w x s u v) :
    Reads p b w x v (g.load s 0) :=
  H.mono t.poly t.field.pl (fun z => (g.load_le s z).trans (min_le_right ..))

lemma product_drift {l l' r r'} (tl : g.Team p b w x J.left l l')
    (tr : g.Team p b w x J.right r r') :
    Reads p b w x (l*r^J.m - l'*r'^J.m) g.roof := by
  have t : ∀ i, g.Team p b w x (J.factor i) (repeatOn J l r i) (repeatOn J l' r' i)
    | none => tl
    | some _ => tr
  rw [← repeat_prod, ← repeat_prod]
  exact g.drift H (fun i => (t i).field) (fun i => (t i).load_poly H) (fun i => (t i).delta)

omit H in
lemma Team.extend {u v} (t : g.Team p b w x s u v) {z} (h : x ∣ z) :
    g.Team p b w z s u v := by
  obtain ⟨_,rfl⟩ := h
  exact ⟨t.field.right _,t.poly.right _,t.delta.right _⟩

variable (g) [ChordAPI]

lemma recovery {y} (reserve : Reads p b w x y g.reserve)
    (rd : Reads p b w x y g.common)
    {n : Lens Space} (hn : n.Upgrade g.common g.slit) :
    bill p w (x * g.prize b y) ≤ bill p w (x * n.sheet b y) + g.restore b := by
  apply le_trans _ (g.topup H rd hn)
  have read := H.max (reserve.right _) (H.upgrade_read g.roof_upgrade rd)
  have free : Free p w (x * (g.twin g.base g.sky).sheet b y) (g.prize b y) :=
    Free.finset_prod (fun l _ => H.tap_free read _ (g.bonus_cov l))
  exact (((H.upgrade_del g.roof_upgrade _).del_right _).mul_right _).le.trans free.le

lemma buy {l r L R} (tl : g.Team p b w x J.left l L) (tr : g.Team p b w x J.right r R)
    {n : Lens Space} (hn : n.Upgrade g.common g.slit) :
    bill p w (x * g.prize b (L*R^J.m)) ≤
      bill p w (x * n.sheet b (l*r^J.m)) + g.restore b := by
  have a := g.product_reserve H tl.poly tr.poly
  have rd := H.mono a g.pl_common (fun z => (g.common_le z).trans (min_le_right ..))
  have pl : IsPL g.slit :=
    (g.pl_untilted.const_mul _).add (g.pl_tilted.const_mul _)
  have swap := (H.upgrade_add hn rd (H.mono (product_drift H tl tr) pl g.slit_le)).1
  rw [add_sub_cancel] at swap
  exact (g.recovery H a rd hn).trans (add_le_add swap.le le_rfl)

end Stencil.Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
