module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Yearbook
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.BD
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal

/-!
# Cost and coupons over a yearbook

Era costs approximate realized costs up to additive error tending to
zero (even if either is unbounded). A charge thus mediates both
conditions of a sampling family: the approximation and the coverage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply Pillar
open scoped Ac Topology
open Slots Epic.Crate Register

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {X : Type*} {Y : Type*} {Z : Type*}
variable {U : UFrame I} {book : Books h.gears}

variable {e : U.Epoch}

namespace Affordable
variable {c d f : Cash U}

@[refl] theorem refl (c : Cash U) : Affordable c c :=
  ⟨1, zero_lt_one, .of_forall fun _ => by simp⟩

theorem trans (h : Affordable c d) (k : Affordable d f) : Affordable c f := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  filter_upwards [h, k] with i x y
  rw [mul_assoc]
  exact x.trans (mul_le_mul_of_nonneg_left y ha.le)

theorem change_unit (h : Affordable c d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in U.f, ∀ r : ℝ, 0 ≤ r →
      r / d.unit i ≤ (r / c.unit i) * K := by
  obtain ⟨a, ha, z⟩ := h
  refine ⟨a, ha, ?_⟩
  filter_upwards [z, c.pos, d.pos] with i hi cp dp r hr
  rw [div_mul_eq_mul_div, div_le_div_iff₀ dp cp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi hr

theorem light {α : I → Type*} [∀ i, Lattice (α i)] [∀ i, Ranked (α i)]
    {P Q : ∀ i, α i} (h : Affordable c d) (z : c.Light P Q) : d.Light P Q := by
  obtain ⟨a, _, k⟩ := h.change_unit
  have t := Tendsto.mul_const a z
  rw [zero_mul] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (d.pos.mono fun _ hi => div_nonneg (gap_nonneg ..) hi.le)
    (k.mono fun _ hi => hi _ (gap_nonneg ..))

end Affordable

/-- Transfer of asymptotic prices from eras to years. -/
theorem accuracy {x y : I → ℝ} (h : ∀ᶠ t in U.f, Tendsto x (e.inn t).f (𝓝 (y t)))
    (f : e.Frozen y) : Tendsto (fun i => x i - y i) U.f (𝓝 0) := by
  have : ∀ᶠ t in U.f, Tendsto (fun i => x i - y i) (e.inn t).f (𝓝 0) := by
    filter_upwards [h, f] with t ht ft
    rw [← sub_self (y t)]
    exact ht.sub (tendsto_const_nhds.congr' (ft.mono fun _ => Eq.symm))
  exact fun _ hs => e.eventually_iff.mpr (this.mono fun _ hi => hi hs)

namespace Booklet

variable {l : Booklet h book X} {W : ℝ} {A : I → Tokens}
variable {a b : X → ℝ} {P Q : Receipt h A}

theorem panel_sal (l : Booklet h book X) (e : U.Epoch) (a : X → ℝ) :
    (l.panel e a).Sal U := l.pin_sal _ _ _

namespace Uses
variable (u : l.Uses e W A)
include u

theorem room (ha : SmallFee a) : ∀ᶠ t in U.f, (l.reg e A t).crate.Room a := by
  obtain ⟨c, hc, k⟩ := ha.bound
  exact (u.deep c hc).mono fun _ ht => ⟨ha.nonneg, c, ht, k⟩

theorem panel (ha : SmallFee a) : l.Charges e A a ((l.panel e a).on A) := by
  refine ⟨ha, ?_⟩
  filter_upwards [u.room ha, u.read, u.print, e.fixed] with t r d k f
  exact ⟨_, k.full r, l.pin_sync d f (.of_forall fun _ => rfl)⟩

theorem cost (a : X → ℝ) : e.Frozen (l.cost e A a) := by
  filter_upwards [e.fixed, u.read] with t f d
  filter_upwards [f, d.paid] with i hi p
  rw [Booklet.cost, Booklet.cost, reg, reg, p, hi]

theorem penalty (a b : X → ℝ) : e.Frozen (l.penalty e A a b) := by
  filter_upwards [u.cost a, u.cost (a ⊔ b)] with _ x y
  filter_upwards [x, y] with _ x' y' using congrArg₂ (· - ·) y' x'

theorem coin : ∀ᶠ t in U.f, ∀ᶠ i in (e.inn t).f,
    (l.coin U A).unit i = (l.reg e A t).crate.cash i := by
  filter_upwards [u.read] with t d
  filter_upwards [d.paid] with i hi
  unfold Booklet.coin
  dsimp only
  rw [hi]
  rfl

theorem amount (k : ℝ) : ∀ᶠ t in U.f, ∀ᶠ i in (e.inn t).f,
    (h i).width * (k / W) = ((l.reg e A t).crate.stall i).width * k := by
  filter_upwards [u.width] with t ht
  filter_upwards [ht] with i hi
  rw [← hi, mul_assoc, mul_div_cancel₀ _ u.pos.ne']
  rfl

end Uses
end Booklet

namespace Sync
section
variable {ι : Type*} {α : ι → Type*} {i j : ι} {P Q : α i} {P' Q' : α j}

theorem value (w : ∀ k, α k) (e : i = j) : Sync α (w i) (w j) := by
  subst j; exact .refl

theorem top [∀ k, Top (α k)] (e : i = j) : Sync α (⊤ : α i) (⊤ : α j) :=
  value (fun _ => ⊤) e

variable [∀ k, Lattice (α k)]

theorem inf (h : Sync α P P') (k : Sync α Q Q') : Sync α (P ⊓ Q) (P' ⊓ Q') := by
  cases h; rw [k.eq]; exact .refl

theorem gap [∀ k, Ranked (α k)] (h : Sync α P P') (k : Sync α Q Q') :
    Langlands.gap P Q = Langlands.gap P' Q' := by
  cases h; rw [k.eq]

end
end Sync

namespace Booklet

variable {l : Booklet h book X} {W : ℝ} {A : I → Tokens}
variable {a b : X → ℝ} {P Q : Receipt h A}

set_option backward.isDefEq.respectTransparency.types false in
theorem Uses.top (u : l.Uses e W A) : l.Charges e A 0 ⊤ := by
  refine ⟨.zero, ?_⟩
  filter_upwards [u.read] with t d
  exact ⟨⊤, Register.zero_top _, d.page.mono fun _ => Sync.top⟩

theorem Uses.line (u : l.Uses e W A) {k} (hk : 0 ≤ k) :
    l.Charges e A (fun _ => k) (h.line (k / W) _) := by
  refine ⟨.const hk, ?_⟩
  filter_upwards [u.read, u.amount k, u.fiscal, u.deep _ hk] with t d w f r
  obtain ⟨_, f⟩ := f
  refine ⟨_, f.full_slice r, ?_⟩
  filter_upwards [d.page, w] with i p wi
  rw [Holders.line, wi]
  exact Sync.value (α := (h i).c.Cut) (fun _ => Depths.D _ _) p

namespace Charges

theorem inf (p₁ : l.Charges e A a P) (p₂ : l.Charges e A b Q) :
    l.Charges e A (a ⊔ b) (P ⊓ Q) := by
  refine ⟨p₁.small.sup p₂.small, ?_⟩
  filter_upwards [p₁.full, p₂.full] with t ht kt
  obtain ⟨E, he, e₁⟩ := ht
  obtain ⟨F, hf, e₂⟩ := kt
  exact ⟨_, he.max_inf hf, (e₁.and e₂).mono fun _ w => w.1.inf w.2⟩

theorem pull (z : l.Charges e A a P) (u : l.Uses e W A) {k} (hk : 0 ≤ k) :
    l.Charges e A (eraseFee a k) (h.pull (k / W) P) := by
  refine ⟨z.small.erase hk, ?_⟩
  filter_upwards [z.full, u.amount k, u.fiscal, u.room z.small] with t ht w f r
  obtain ⟨_, f⟩ := f
  obtain ⟨E, he, hE⟩ := ht
  refine ⟨_, he.pull_erase f.special.healthy r hk, ?_⟩
  filter_upwards [hE, w] with i hi wi
  rw [Holders.pull, wi]
  exact Sync.map id (Q := (h i).c.Cut) (fun _ T => (tau _ _).pull T) hi

theorem gap (p₁ : l.Charges e A a P) (p₂ : l.Charges e A b Q)
    (u : l.Uses e W A) :
    Tendsto (fun i => Langlands.gap (P i) (Q i) / (l.coin U A).unit i -
      l.penalty e A a b i) U.f (𝓝 0) := by
  refine accuracy (x := fun i => Langlands.gap (P i) (Q i) / _) ?_ (u.penalty a b)
  filter_upwards [p₁.full, p₂.full, u.coin, u.fiscal, u.room p₁.small, u.room p₂.small]
    with t ht kt c f ra rb
  obtain ⟨_, f⟩ := f
  obtain ⟨E, he, e₁⟩ := ht
  obtain ⟨F, hf, e₂⟩ := kt
  refine Tendsto.congr' ?_ (f.limit (Full.penalty_limit he hf f.special.healthy ra rb))
  filter_upwards [e₁, e₂, c] with i i₁ i₂ ci
  rw [i₁.gap i₂, ci]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem light_iff (p₁ : l.Charges e A a P) (p₂ : l.Charges e A b Q)
    (u : l.Uses e W A) :
    (l.coin U A).Light P Q ↔ Tendsto (l.penalty e A a b) U.f (𝓝 0) := by
  unfold Cash.Light Cash.pays
  constructor
  · intro t
    simpa using t.sub (p₁.gap p₂ u)
  · intro t
    simpa using (p₁.gap p₂ u).add t

set_option backward.isDefEq.respectTransparency.types false in
theorem light (p₁ : l.Charges e A a P) (p₂ : l.Charges e A b Q)
    (u : l.Uses e W A) {c} (f : Affordable (l.coin U A) c)
    (t : Tendsto (l.penalty e A a b) U.f (𝓝 0)) : c.Light P Q :=
  f.light ((p₁.light_iff p₂ u).mpr t)

set_option backward.isDefEq.respectTransparency.types false in
theorem anti (p₁ : l.Charges e A a P) (p₂ : l.Charges e A b Q)
    (u : l.Uses e W A) {c} (f : Affordable (l.coin U A) c)
    (z : b ≤ a) : c.Light P Q := by
  apply p₁.light p₂ u f
  unfold Booklet.penalty
  simp only [sup_eq_left.mpr z, sub_self]
  exact tendsto_const_nhds

theorem thick (p₁ : l.Charges e A a P) (u : l.Uses e W A)
    {c} (f : Affordable (l.coin U A) c) : h.Thick c P := by
  obtain ⟨k, hk, w⟩ := p₁.small.bound
  exact ⟨_, div_nonneg hk u.pos.le, (u.line hk).anti p₁ u f w⟩

end Charges

theorem Uses.meet (u : l.Uses e W A)
    {J : Type*} (s : Finset J) (a : J → X → ℝ) (P : J → Receipt h A)
    (z : ∀ j ∈ s, l.Charges e A (a j) (P j)) :
    l.Charges e A (maxFee s a) (fun i => s.inf (P · i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, maxFee_empty]
    exact u.top
  | @insert j s hj ih =>
    simp only [Finset.inf_insert, maxFee_insert hj]
    rw [Finset.forall_mem_insert] at z
    exact z.1.inf (ih z.2)

end Booklet

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
