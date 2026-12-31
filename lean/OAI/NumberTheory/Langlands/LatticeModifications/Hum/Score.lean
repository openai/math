module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Staff
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Change
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The prices of missing reach

In a context-parameter bank under Crystal's density criterion. Reduction
to an analytic surface lemma: a low-density shift of one simplex into
another, controlling integrals of printed densities on a price band.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal
open scoped BigOperators
open MeasureTheory

variable {ι J : Type} [Fintype ι] [Fintype J] {o : Order (Fintype.card ι)}

structure Paint (p : (ι → ℝ) → ℝ) (r : ℝ) : Prop where
  meas : Measurable p
  nonneg : ∀ x, 0 ≤ p x
  le_one : ∀ x, p x ≤ 1
  zero : ∀ x, x ∉ simplex 1 r → p x = 0

structure Surface (b : Belt o) (px py : J → (ι → ℝ) → ℝ) (pz : (ι → ℝ) → ℝ)
    (Q : Aperture ι) : Prop where
  x : ∀ j, Paint (px j) b.r
  y : ∀ j, Paint (py j) o.b
  z : Paint pz b.r
  low : ∀ j v, v ∈ simplex 1 b.l → px j v = 1
  charge : ∀ j, (∫ v, py j v) ≤ o.margin / 2 * vol (Fintype.card ι) (o.tip * o.b)
  pass :
      Fintype.card J = 1 ∧ PassOn Q o.T b.r o.b px py pz ∨
      o.T.N ≤ Fintype.card J ∧ PassOn Q o.T o.b b.r py px pz

structure SurfaceAPI : Prop where
  shift {ι J : Type} [Fintype ι] [Fintype J] [Nonempty J] {o : Order (Fintype.card ι)}
      {b : Belt o} {px py : J → (ι → ℝ) → ℝ} {pz} {Q} :
    Surface b px py pz Q →
    (𝔼 j, (vol (Fintype.card ι) b.r - ∫ v, px j v)) ≤
      vol (Fintype.card ι) b.r - (∫ v, pz v) + (3 * o.e / 4) * b.area


/-- Reading exercise: from a bank of incidences, the price inequality. -/
structure Exam (J ι : Type) [Fintype J] [Fintype ι] (o : Order (Fintype.card ι)) where
  x : J → Staff o
  y : J → Staff o
  z : Staff o
  R : ∀ j, RAM (x j).αᵒᵈ (y j).αᵒᵈ z.αᵒᵈ
  sees : ∀ j, (R j).rel (x j).a (y j).a z.a
  cheap : ∀ j, gap (y j).low ⊥ ≤ o.thresh
  clear :
    Fintype.card J = 1 ∧ DensityCriterion ι o.T
      (fun j => (x j).j) (fun j => (y j).j) z.j R
    ∨ o.T.N ≤ Fintype.card J ∧ DensityCriterion ι o.T
      (fun j => (y j).j) (fun j => (x j).j) z.j (fun j => (R j).swap)


namespace Exam

variable (e : Exam J ι o) (b : Belt o)

lemma partner (j : J) : Partner (e.x j).j (e.y j).j e.z.j (e.R j) := by
  rcases e.clear with h|h
  · exact h.2.partner _
  let p := h.2.partner j
  exact {
    cost := fun ha hb hc => p.cost hb ha (by rwa [add_comm])
    shift := fun h hs ht => by rw [add_comm]; exact p.shift h ht hs }

lemma zero (j : J) {t : ℝ} (ht : 0 ≤ t) (a : (e.y j).α) :
    (e.R j).rel ((e.x j).J t) a (e.z.J t) := by
  have le : (e.y j).J 0 ≤ a := (e.y j).J_zero.le.trans bot_le
  exact (e.R j).right ((e.partner j).cost ht le_rfl (by simp)) le

lemma tie (j : J) : (e.R j).rel ((e.x j).notch b) (e.y j).low (e.z.notch b) := by
  have hl : (e.x j).J b.l ≤ (e.x j).a ⊔ (e.x j).J b.l := le_sup_right
  have ho : e.z.notch b ≤ e.z.J b.r := inf_le_right
  apply (e.R j).sup_left
  · apply (e.R j).sup_right
    · refine (e.R j).out ((e.R j).inf ((e.R j).left (e.sees j) ?_)
        ((e.R j).left (e.zero j b.first _) hl)) ?_
      · exact (show (e.x j).a ≤ _ from le_sup_left)
      · exact (show e.z.notch b ≤ e.z.a ⊔ e.z.J b.l from inf_le_left)
    · exact (e.R j).mono ((e.partner j).cost b.first o.b_pos.le b.narrow) hl le_rfl ho
  · exact (e.R j).out (e.zero j b.pos.le _) ho

lemma lead (i) (j : J) :
    (e.R j).rel ((e.x j).lowerAt (i+1) ((e.x j).notch b))
      ((e.y j).lowerAt 1 (e.y j).low)
      (e.z.lowerAt (i+2) (e.z.notch b)) := by
  have h := (e.partner j).shift (e.tie b j) (o.t_nonneg (i+1)) (o.t_nonneg 1)
  rw [show o.t (i+1) + o.t 1 = o.t (i+2) by simp only [Order.t]; push_cast; ring] at h
  exact h

omit [Fintype J] in
private lemma paint {x : Staff o} {B} {s : Shot x.j B} {p : (ι → ℝ) → ℝ}
    (h : Print s p) : Paint p s.hi :=
  ⟨h.measurable, h.nonneg, h.le_one, fun _ => h.zero⟩

variable [Nonempty J] (S : SurfaceAPI)
include S

lemma residual {i : ℕ} (hi : i + 3 < o.n) :
    (𝔼 j, (e.x j).residual b i) ≤
      e.z.residual b (i+3) + o.step * ((3 * o.e / 4) * b.mass) := by
  let sx := fun j => (e.x j).strip b le_rfl b.le (i+1) (by omega)
  let sy := fun j => (e.y j).nib
  let sz {B} hr (he : B ≤ o.L) := e.z.strip b hr he (i+2) (by omega)
  suffices ∃ B hr he, ∃ Q : Aperture ι, ∃ px py : J → _, ∃ pz,
      (∀ j, Print (sx j) (px j)) ∧ (∀ j, Print (sy j) (py j)) ∧ Print (@sz B hr he) pz ∧
      (Fintype.card J = 1 ∧ PassOn Q o.T b.r o.b px py pz ∨
        o.T.N ≤ Fintype.card J ∧ PassOn Q o.T o.b b.r py px pz) by
    obtain ⟨_, _, _, Q, px, py, pz, hx, hy, hz, hp⟩ := this
    have s : Surface b px py pz Q :=
      ⟨fun j => paint (hx j), fun j => paint (hy j), paint hz, fun j _ => (hx j).one,
       fun j => Staff.nib_limit (hy j) (e.cheap j), hp⟩
    refine (Finset.expect_le_expect fun j _ => Staff.prior (hx j)).trans ?_
    rw [← Finset.mul_expect, ← Finset.mul_expect]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S.shift s) o.unit)
      o.step_pos.le).trans ?_
    rw [mul_add, mul_add, Belt.mass, mul_left_comm (3 * o.e / 4)]
    exact add_le_add (Staff.after hz hi) le_rfl
  rcases e.clear with ⟨hn, h⟩|⟨hn, h⟩
  · obtain ⟨Q, px, py, pz, hx, hy, hz, hp⟩ := h.recover sx sy
      (sz (le_add_of_nonneg_right o.b_pos.le) b.ends) (e.lead b i)
    exact ⟨_, _, _, Q, px, py, pz, hx, hy, hz, Or.inl ⟨hn,hp⟩⟩
  · obtain ⟨Q, py, px, pz, hy, hx, hz, hp⟩ := h.recover sy sx
      (sz (le_add_of_nonneg_left o.b_pos.le) (by rw [add_comm]; exact b.ends)) (e.lead b i)
    exact ⟨_, _, _, Q, px, py, pz, hx, hy, hz, Or.inr ⟨hn,hp⟩⟩

omit S in
private lemma tally (x z : ℕ → ℝ) {m : ℕ} (hm : 4 ≤ m)
    (c t : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, i + 3 < m → x i ≤ z (i+3) + c)
    (hx : ∀ i, i < m → x i ≤ t) (hz : ∀ i, 0 ≤ z i) :
    ∑ i ∈ Finset.range m, x i ≤ ∑ i ∈ Finset.range m, z i + (m*c + 3*t) := by
  let n := m - 3
  have he : n + 3 = m := by omega
  calc
    _ = ∑ i ∈ Finset.range n, x i + ∑ i ∈ Finset.range 3, x (n+i) := by
      rw [← Finset.sum_range_add, he]
    _ ≤ ∑ i ∈ Finset.range n, (z (3+i) + c) + ∑ _i ∈ Finset.range 3, t := by
      apply add_le_add <;> apply Finset.sum_le_sum <;> intro i hi <;>
        rw [Finset.mem_range] at hi
      · rw [add_comm 3]
        exact h i (by omega)
      · exact hx _ (by omega)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [add_assoc]
      push_cast
      apply add_le_add
      · rw [← show 3 + n = m by omega, Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hz _)
      · exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hc) le_rfl

lemma window :
    (𝔼 j, ((e.x j).price b.r - (e.x j).price b.l)) ≤
      e.z.price b.r - e.z.price b.l + o.e * o.h * b.mass := by
  simp_rw [← Staff.residual_sum]
  rw [Finset.expect_sum_comm]
  apply le_trans (tally _ _ o.four_le (o.step * ((3 * o.e / 4) * b.mass))
    (o.step * b.mass) ?_ (fun _ hi => e.residual b S hi) ?_ (e.z.residual_nonneg b))
  · apply add_le_add le_rfl
    have sn : (o.n : ℝ) * o.step = o.h := o.t_n
    rw [← mul_assoc, sn]
    linarith [mul_le_mul_of_nonneg_right o.step_small b.mass_nonneg]
  · exact mul_nonneg o.step_pos.le (mul_nonneg (by linarith [o.e_pos]) b.mass_nonneg)
  · exact fun _ hi => Finset.expect_le Finset.univ_nonempty fun j _ =>
      (e.x j).residual_le b hi

theorem pass : (𝔼 j, (e.x j).price o.C) ≤ e.z.price o.C + o.loss := by
  have h := Belt.telescope (o := o)
    (fun r => (𝔼 j, (e.x j).price r) - (e.z.price r + o.e * o.h * o.mass r))
    (fun b => by
      have g := e.window b S
      rw [Finset.expect_sub_distrib, b.mass_eq] at g
      linarith)
  simp [Staff.price_zero, o.mass_zero] at h
  exact h

end Exam


variable {I : Type} {g : I → Gear} {U : UFrame I}

def Bill.staff {d : ℕ} {o : Order d} {X : Wire g} {x : Sleeve X}
    (b : Bill U o x) (hu : 0 < o.u) (p : Cut X) : Staff o where
  α := b.Tray
  j := b.width hu
  unit := b.density
  a := b.read p


variable {X Y : J → Wire g} {Z : Wire g}
    {f : ∀ j, Pair (X j) (Y j) Z} {x : ∀ j, Sleeve (X j)} {y : ∀ j, Sleeve (Y j)}
    {z : Sleeve Z} {haze : ℝ≥0∞} {θ : ℝ} [Nonempty J]

theorem Delivery.gives (D : Delivery U ι o f x y z haze θ) (S : SurfaceAPI) (hθ : 0 ≤ θ) :
    GiftCore U f x y z (.ofReal θ) (haze + ENNReal.ofReal o.loss) := by
  intro p q r hr hp hq cheap
  rcases o.unit.eq_or_lt with hu|hu
  · apply coins_le
    intro j
    apply ((D.detects j).take_le (p j) (hp j)).trans
    rw [← hu, zero_mul, mul_zero, ENNReal.ofReal_zero, add_zero]
    exact le_add_left le_self_add
  let e : Exam J ι o := {
    x := fun j => (D.input j).staff hu (p j)
    y := fun j => (D.param j).staff hu (q j)
    z := D.dest.staff hu r
    R := fun j => (D.pair j).ram
    sees := fun j => (D.pair j).read (hr j)
    cheap := fun j => (D.crown j).bound hθ (q j) (hq j) (cheap j)
    clear := D.clear hu }
  calc
    _ ≤ coins (fun j => haze + ENNReal.ofReal ((e.x j).price o.C)) :=
      coins_mono fun j => (D.detects j).bound (p j) (hp j)
    _ ≤ haze + ENNReal.ofReal (e.z.price o.C + o.loss) := by
      rw [coins_add, coins_const, coins_ofReal]
      · exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (e.pass S))
      · exact fun _ => gap_nonneg ..
    _ ≤ _ := by
      rw [add_left_comm (z.take U r)]
      exact add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add (D.charges.bound r) le_rfl))


lemma SurfaceAPI.gift (S : SurfaceAPI) : GiftAPI :=
  ⟨fun hθ D => D.gives S hθ⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
