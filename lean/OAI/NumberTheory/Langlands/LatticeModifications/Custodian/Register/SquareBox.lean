module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Square
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact

/-!
# Constraint saturation gives the rectangular law

If the joint revenue meets or exceeds the additive prediction, equality
holds. The box charges the combined fee by Blend; its cost cannot exceed
the additive prediction by the colength bound. Therefore the box has no
surplus cost and is full.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register

open Filter Mirror Epic
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear} {X Y Z : Wire g}
    {A : Type*} {B : Type*} {C : Type*}
variable {p : Register U g A X} {q : Register U g B Y} {s : Register U g C Z}
    {a : A → ℝ} {b : B → ℝ}

private theorem tight {x} (hp : p.Fiscal x) (ha : p.crate.Room a)
    {E : Plate g X} (h : p.Pays a E)
    {w : I → ℝ} {d} (hw : Tendsto w U.f (𝓝 d))
    (bound : ∀ᶠ i in U.f, gap ⊤ (E i) / p.crate.cash i ≤ w i)
    (le : d ≤ p.crate.value a) :
    p.Full a E ∧ d = p.crate.value a := by
  obtain ⟨F, hF⟩ := hp.exists_full ha
  let u i := gap (E i) (F i) / p.crate.cash i
  let v i := gap ⊤ (F i) / p.crate.cash i
  have z : Tendsto (fun i => u i + w i - v i) U.f (𝓝 (0 + d - p.crate.value a)) :=
    ((hp.spans hF h).add hw).sub (hp.value hF ha)
  let G i := gap (p.pre F i) (p.pre E i) / p.crate.cash i
  have hz (i) : 0 ≤ G i := div_nonneg (gap_nonneg ..) (p.crate.cash_pos _).le
  have hz' : ∀ᶠ i in U.f, G i ≤ u i + w i - v i := by
    filter_upwards [bound, hp.epi] with i hi he
    have eq : gap (p.pre F i) (p.pre E i) = gap (F i) (E i) :=
      (Mor.gap_gc ..).symm.trans (congrArg (gap · (E i)) (he.push_pull _))
    apply le_trans _ (sub_le_sub (add_le_add le_rfl hi) le_rfl)
    unfold u v G
    rw [eq, ← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ (p.crate.cash_pos _).le
    simp only [gap, top_inf_eq, inf_comm (E i)]
    exact le_of_eq (by ring)
  rw [zero_add] at z
  have eq := le.antisymm <| sub_nonneg.mp (ge_of_tendsto z (hz'.mono fun i => (hz i).trans))
  rw [eq, sub_self] at z
  have below : p.crate.Below (p.pre F) (p.pre E) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z (.of_forall hz) hz'
  exact ⟨⟨h, fun T hT => (Crate.Full.spans hF _ hT).trans below⟩, eq⟩

variable {f : ∀ i, Mor (X i ⊗ₒ Y i) (Z i)} {l : C → A} {r : C → B}

theorem Square.deep (h : p.Square q s f l r) {t} (hd : s.crate.Deep t) :
    p.crate.Deep t ∧ q.crate.Deep t := by
  obtain ⟨_, k⟩ := h.blend
  refine ⟨⟨hd.1, ?_⟩, ⟨hd.1, ?_⟩⟩
  · filter_upwards [hd.2, k.blend.width] with i hi e
    rwa [e.1]
  · filter_upwards [hd.2, k.blend.width] with i hi e
    rwa [e.2]

theorem Square.room (h : p.Square q s f l r) (w : s.FitsPair a b) :
    p.crate.Room a ∧ q.crate.Room b ∧ s.crate.Room (combined l r a b) := by
  obtain ⟨d, e, hd, he, v, g₁, g₂⟩ := w.depth
  exact ⟨⟨w.nn, _, (h.deep v).1, fun _ => (g₁ _).trans (le_add_of_nonneg_right he)⟩,
    ⟨w.nn', _, (h.deep v).2, fun _ => (g₂ _).trans (le_add_of_nonneg_left hd)⟩,
    fun _ => add_nonneg (w.nn _) (w.nn' _), _, v, fun _ => add_le_add (g₁ _) (g₂ _)⟩

private theorem Square.law (h : p.Square q s f l r) (w : s.FitsPair a b)
    {x y} (hp : p.Fiscal x) (hq : q.Fiscal y)
    {E F} (he : p.Full a E) (hf : q.Full b F) :
    s.Full (combined l r a b) (boxed f E F) ∧
    y * p.crate.value a + x * q.crate.value b = s.crate.value (combined l r a b) := by
  obtain ⟨ma, mb, mc⟩ := h.room w
  obtain ⟨_, k⟩ := h.blend
  obtain ⟨_, hs⟩ := h.fiscal
  obtain ⟨d, hd, deep⟩ := h.depth
  have rx := hp.rank_limit hd (h.deep deep).1
  have ry := hq.rank_limit hd (h.deep deep).2
  have low : y * p.crate.value a + x * q.crate.value b ≤
      s.crate.value (combined l r a b) := by
    obtain ⟨_, _, hp', hq', cost⟩ := h.revenue
    rw [tendsto_nhds_unique rx (hp'.rank_limit hd (h.deep deep).1),
      tendsto_nhds_unique ry (hq'.rank_limit hd (h.deep deep).2)]
    exact cost _ _ w
  have pay : s.Pays (combined l r a b) (boxed f E F) :=
    k.pays hp hq hs w.nn w.nn' mc (by rintro _ _ _ ⟨rfl, rfl⟩; exact le_rfl) he.pay hf.pay
  refine tight hs mc pay ((ry.mul (hp.value he ma)).add (rx.mul (hq.value hf mb))) ?_ low
  filter_upwards [k.blend.width, h.unit, h.iso] with i wd u iso
  let m := (g i).c.ev.map (f i)
  have top : m.push ⊤ = ⊤ := by
    have := ((g i).c.ev.map_isIso iso).epic.push_pull ⊤
    rwa [Mor.pull_top] at this
  have hz := (m.gap_push ⊤ ((g i).g.rect (E i) (F i))).trans ((g i).g.colength_bound ..)
  rw [top] at hz
  refine (div_le_div_of_nonneg_right hz (s.crate.cash_pos i).le).trans (le_of_eq ?_)
  show _ = _ / _ * (_ / p.crate.cash i) + _ / _ * (_ / q.crate.cash i)
  rw [div_mul_div_comm, div_mul_div_comm, add_div]
  have cash : (q.crate.stall i).unit * p.crate.cash i = s.crate.cash i := by
    unfold Crate.cash Stall.cash; rw [← u, wd.1]; ring
  have cash' : (p.crate.stall i).unit * q.crate.cash i = s.crate.cash i := by
    unfold Crate.cash Stall.cash; rw [← u, wd.2]; ring
  rw [cash, cash', mul_comm (gap ..), mul_comm (gap ⊤ (F i))]

theorem Square.boxed (h : p.Square q s f l r) : p.Boxed q s f l r := by
  intro a b w E F he hf
  obtain ⟨_, _, hp, hq, _⟩ := h.revenue
  exact (h.law w hp hq he hf).1

theorem Square.value (h : p.Square q s f l r) (w : s.FitsPair a b)
    {x y} (hp : p.Fiscal x) (hq : q.Fiscal y) :
    s.crate.value (combined l r a b) = y * p.crate.value a + x * q.crate.value b := by
  obtain ⟨_, he⟩ := hp.exists_full (h.room w).1
  obtain ⟨_, hf⟩ := hq.exists_full (h.room w).2.1
  exact (h.law w hp hq he hf).2.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register
