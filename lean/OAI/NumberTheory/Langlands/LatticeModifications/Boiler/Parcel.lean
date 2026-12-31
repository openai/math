module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gift
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.SlabRect
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Gain

import Mathlib.Algebra.BigOperators.Field

/-!
# Raw delivery, at slab thickness

Annual Hall tests use cuts above the yearly kernel of reduction;
the Hall conclusion should hold uniformly across all spectators
and cuts. For this, descend the gift to an annual test, then
shift the output sleeve base back (this is the cost of admitting
the small extra fees to improve the available aperture).

For corners with masks, note that there is no need to choose an
annual mask above the kernel: enlarge it at final use.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Parcel

open Mirror Hum Filter Topology
open scoped Ac ENNReal

variable {J : Type} [Fintype J]
section

variable {g : Gear} {X Y : J → g.N} {Z : g.N}

abbrev Bat (g : Gear) := {x : g.N // g.c.rank x = 1}

def Gives (f : ∀ j, Mor (X j ⊗ₒ Y j) Z) (ax bx : ∀ j, g.c.Cut (X j))
    (ay by_ : ∀ j, g.c.Cut (Y j)) (bz : g.c.Cut Z)
    (mx my : J → ℝ) (mz t l B : ℝ) : Prop :=
  ∀ (d e : Bat g) (p : ∀ j, g.c.Cut (X j ⊗ₒ d.val))
    (q : ∀ j, g.c.Cut (Y j ⊗ₒ e.val)) (r : g.c.Cut (Z ⊗ₒ (d.val ⊗ₒ e.val))),
    (∀ j, g.g.Block (p j) (q j) (f j) r ∧ p j ≤ g.c.wr (ax j) d.val ∧
      q j ≤ g.c.wr (ay j) e.val ∧
      gap (g.c.wr (ay j) e.val) (q j ⊔ g.c.wr (by_ j) e.val) / my j ≤ t) →
    gap r (g.c.wr bz (d.val ⊗ₒ e.val)) / mz ≤ B →
    (∑ j, gap (p j) (g.c.wr (bx j) d.val) / mx j) / Fintype.card J ≤
      gap r (g.c.wr bz (d.val ⊗ₒ e.val)) / mz + l

end

section

variable {I : Type} {U : UFrame I} {g : I → Gear}

private lemma within {X : Wire g} {a : Sleeve X} {p : Cut X}
    (h : ∀ᶠ i in U.f, p i ≤ a.cap i) : a.within U p :=
  (gain_congr a.m (h.mono fun _ hi => gap_eq_zero.mpr hi)).trans (gain_zero ..)


variable [Nonempty J]

private lemma pay {x : J → I → ℝ} {z l : I → ℝ} {X : J → ℝ≥0∞} {Z L : ℝ≥0∞} {B : ℝ}
    (hx : ∀ j, Tendsto (fun i => ENNReal.ofReal (x j i)) U.f (𝓝 (X j)))
    (hz : Tendsto (fun i => ENNReal.ofReal (z i)) U.f (𝓝 Z))
    (hb : ∀ᶠ i in U.f, z i ≤ B) (hp : ∀ᶠ i in U.f, 0 ≤ z i)
    {e} (hl : Tendsto l U.f (𝓝 e)) (he : L < .ofReal e)
    (h : coins X ≤ Z + L) :
    ∀ᶠ i in U.f, (∑ j, x j i) / Fintype.card J ≤ z i + l i := by
  have fin := le_of_tendsto hz (hb.mono fun _ hi => ENNReal.ofReal_le_ofReal hi)
  have lt := h.trans_lt (ENNReal.add_lt_add_left (fin.trans_lt ENNReal.ofReal_lt_top).ne he)
  have np : 0 < Fintype.card J := Fintype.card_pos
  have num : (Fintype.card J : ℝ≥0∞) ≠ 0 := by positivity
  have aa := ENNReal.Tendsto.div_const
    (tendsto_finsetSum Finset.univ (fun j _ => hx j)) (Or.inr num)
  have bb := hz.add (ENNReal.tendsto_ofReal hl)
  have ep := ENNReal.ofReal_pos.mp (zero_le.trans_lt he)
  filter_upwards [aa.eventually_lt bb lt, hp, hl.eventually (le_mem_nhds ep)] with i hi p q
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg p q)).mp
  rw [ENNReal.ofReal_add p q, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  have est (s : Finset J) : ENNReal.ofReal (∑ j ∈ s, x j i) ≤ ∑ j ∈ s, ENNReal.ofReal (x j i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  exact (ENNReal.div_le_div_right (est _) _).trans hi.le

variable {X Y : J → Wire g} {Z : Wire g} {f : ∀ j, Pair (X j) (Y j) Z}
    {x : ∀ j, Sleeve (X j)} {y : ∀ j, Sleeve (Y j)} {z : Sleeve Z}

theorem dispatch {T L : ℝ≥0∞} {t l : I → ℝ} {a b : ℝ}
    (gx : ∀ j, ∀ᶠ i in U.f, 0 < (x j).m i)
    (gy : ∀ j, ∀ᶠ i in U.f, 0 < (y j).m i)
    (gz : ∀ᶠ i in U.f, 0 < z.m i)
    (gift : Gift U f x y z T L)
    (ht : Tendsto t U.f (𝓝 a)) (ta : ENNReal.ofReal a ≤ T)
    (hl : Tendsto l U.f (𝓝 b)) (lb : L < .ofReal b)
    (B : ℝ) :
    ∀ᶠ i in U.f, Gives (fun j => f j i)
      (fun j => (x j).cap i) (fun j => (x j).base i)
      (fun j => (y j).cap i) (fun j => (y j).base i) (z.base i)
      (fun j => (x j).m i) (fun j => (y j).m i) (z.m i) (t i) (l i) B := by
  have ne (i) : Nonempty (Bat (g i)) := ⟨_,(g i).c.unit_rank⟩
  refine U.eventually_forall.mpr fun d => U.eventually_forall.mpr fun e =>
    U.eventually_forall.mpr fun p => U.eventually_forall.mpr fun q =>
    U.eventually_forall.mpr fun r => Ultrafilter.eventually_imp.mpr fun h =>
    Ultrafilter.eventually_imp.mpr fun hb => ?_
  let D : Wire g := fun i => (d i).val
  let E : Wire g := fun i => (e i).val
  have take := gift D E (fun i => (d i).property) (fun i => (e i).property)
    (fun j i => p i j) (fun j i => q i j) r (fun j => h.mono fun _ hh => (hh j).1)
    (fun j => within (h.mono fun _ hh => (hh j).2.1))
    (fun j => within (h.mono fun _ hh => (hh j).2.2.1))
    (fun j => le_trans (le_of_tendsto_of_tendsto
      (gain_tendsto' (gy j) _) (ENNReal.tendsto_ofReal ht)
      (h.mono fun _ hh => ENNReal.ofReal_le_ofReal (hh j).2.2.2)) ta)
  exact pay (fun j => gain_tendsto' (gx j) _) (gain_tendsto' gz _) hb
    (gz.mono fun _ h => div_nonneg (gap_nonneg ..) h.le) hl lb take

end


section
variable {g : Gear} {X Y : J → g.N} {Z : g.N}
  {f : ∀ j, Mor (X j ⊗ₒ Y j) Z}
  {ay K : ∀ j, g.c.Cut (Y j)} {bz : g.c.Cut Z}
  {mx my : J → ℝ} {mz t l B h η e : ℝ}

def Pack (f : ∀ j, Mor (X j ⊗ₒ Y j) Z) (K : ∀ j, g.c.Cut (Y j))
    (mx my : J → ℝ) (mz h t e : ℝ) : Prop :=
  ∀ (E : g.N), g.c.rank E = 1 → ∀ S : ∀ j, g.c.Cut (Y j ⊗ₒ E),
    (∀ j, g.c.size (⊤ : g.c.Cut (Y j ⊗ₒ E)) - g.c.size (S j ⊔ g.c.wr (K j) E) ≤ h*my j*t) →
    g.g.SlimRow h f (fun j => mz / (Fintype.card J * mx j)) S (e*mz)

private lemma floor_gap {c : g.c.Cut Z} {k} (hh : 0 ≤ h) (hk : h ≤ k)
    (wk : k ≤ g.c.W) (hc : g.g.Slim h c) :
    gap c (g.g.floor k Z) = g.g.thin h c + (k-h) * g.c.rank Z ∧
      gap c (g.g.floor k Z) ≤ k*g.c.rank Z := by
  have slim := (g.g.floor_anti hk Z).trans hc
  rw [gap, inf_eq_right.mpr slim]
  refine ⟨?_, g.g.thin_le (hh.trans hk) wk c⟩
  change g.g.c.size _ - g.g.c.size _ = _
  rw [Gadget.thin, g.g.size_floor hh (hk.trans wk), g.g.size_floor (hh.trans hk) wk]
  change _ = _ + _ * g.g.rank Z
  ring

private lemma pay_deficit (a k s : g.c.Cut Z) (h : k ≤ a) :
    gap a (s ⊓ a ⊔ k) ≤ g.c.size (⊤ : g.c.Cut Z) - g.c.size (s ⊔ k) := by
  rw [sup_comm _ k, ← sup_inf_assoc_of_le _ h, sup_comm k, inf_comm]
  have le := gap_mono_left (le_top (a := a)) (s ⊔ k)
  rw [gap, gap, top_inf_eq] at le
  rw [gap, ← inf_assoc, inf_idem]
  exact le

lemma Gives.pack
    (u : Gives f ⊤ (fun j => g.g.floor h (X j)) ay K bz mx my mz (h*t) l B)
    (hp : 0 ≤ h) (he : 0 ≤ η) (room : h + η ≤ g.c.W)
    (py : ∀ j, 0 < my j) (pz : 0 < mz)
    (left : ∀ j, K j ≤ ay j) (right : g.g.Slim (h+η) bz)
    (bound : (h+η)*(g.c.rank Z / mz) ≤ B)
    (err : η*(g.c.rank Z / mz) + l ≤ h*e) :
    Pack f K mx my mz h t e := by
  intro E e S cost D d p slim v hv block
  have hk : h ≤ h+η := le_add_of_nonneg_right he
  have gb := gap_anti_right (g.c.wr_mono (Y := D ⊗ₒ E) right) v
  change g.c.rank D = 1 at d
  have rank : g.c.rank (Z ⊗ₒ (D ⊗ₒ E)) = g.c.rank Z := by
    rw [g.c.isRank.tensor,g.c.isRank.tensor,d,e,one_mul,mul_one]
  obtain ⟨shift,price⟩ := floor_gap hp hk room hv
  rw [rank] at shift price
  rw [g.g.wr_floor] at gb
  have pay := u ⟨D,d⟩ ⟨E,e⟩ p (fun j => S j ⊓ g.c.wr (ay j) E) v
  apply (div_le_div_iff_of_pos_right pz).mp
  refine le_trans ?_ (le_trans (pay ?_ ?_) ?_)
  · apply le_of_eq
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [g.g.wr_floor,gap,inf_eq_right.mpr (slim j)]
    change _ = g.g.thin h (p j) / _ / _
    rw [div_mul_eq_mul_div, mul_comm mz, div_right_comm, mul_div_cancel_right₀ _ pz.ne']
    ring
  · intro j
    refine ⟨Palet.Leads.mono (block j) (g.g.rect_mono le_rfl inf_le_left) le_rfl, ?_,
      inf_le_right, (div_le_iff₀ (py j)).mpr ?_⟩
    · rw [Pi.top_apply, g.c.wr_top]; exact le_top
    · exact (pay_deficit _ _ _ (g.c.wr_mono (left j))).trans ((cost j).trans_eq (by ring))
  · refine (div_le_div_of_nonneg_right (gb.trans price) pz.le).trans ?_
    rwa [mul_div_assoc]
  · refine (add_le_add (div_le_div_of_nonneg_right (gb.trans_eq shift) pz.le) le_rfl).trans ?_
    rw [add_sub_cancel_left, add_div, add_div, mul_div_assoc, add_assoc, ← mul_assoc h,
      mul_div_cancel_right₀ _ pz.ne']
    exact add_le_add le_rfl err


lemma pack_one {X Y : g.N} {f : Mor (X ⊗ₒ Y) Z} {k : g.c.Cut Y} {a}
    (u : Pack (fun _ : Unit => f) (fun _ => k) (fun _ => mz) (fun _ => a) mz h t e)
    (pos : 0 < mz) (E : g.N) (r : g.c.rank E = 1)
    (S : g.c.Cut (Y ⊗ₒ E))
    (cost : g.c.size (⊤ : g.c.Cut (Y ⊗ₒ E)) - g.c.size (S ⊔ g.c.wr k E) ≤ h*a*t) :
    g.g.SlimHall h f S (e*mz) := by
  intro D d p slim v hv block
  simpa [pos.ne'] using
    u E r (fun _ => S) (fun _ => cost) D d (fun _ => p) (fun _ => slim) v hv (fun _ => block)

end

variable [Nonempty J] {I : Type} {U : UFrame I} {g : I → Gear}
variable {X Y : J → Wire g} {Z : Wire g} {f : ∀ j, Pair (X j) (Y j) Z}
    {x : ∀ j, Sleeve (X j)} {y : ∀ j, Sleeve (Y j)} {z : Sleeve Z}

theorem deliver {T L : ℝ≥0∞} {t e h η B : ℝ} {a : I → ℝ}
    (gift : Gift U f x y z T L)
    (thresh : ENNReal.ofReal (h*t) ≤ T)
    (loss : L < .ofReal (h * (e/2)))
    (gx : ∀ j, ∀ᶠ i in U.f, 0 < (x j).m i)
    (gy : ∀ j, ∀ᶠ i in U.f, 0 < (y j).m i)
    (gz : ∀ᶠ i in U.f, 0 < z.m i)
    (ha : Tendsto a U.f (𝓝 h)) (hn : 0 ≤ η)
    (year : ∀ᶠ i in U.f, 0 ≤ a i ∧ a i + η ≤ min (g i).c.W 1 ∧ η*B ≤ a i*(e/2))
    (bound : ∀ᶠ i in U.f, (g i).c.rank (Z i) / z.m i ≤ B)
    (left : ∀ j, (x j).cap = ⊤ ∧
      (x j).base = fun i => (g i).g.floor (a i) (X j i))
    (right : ∀ j, (y j).base ≤ (y j).cap)
    (output : ∀ᶠ i in U.f, (g i).g.Slim (a i+η) (z.base i)) :
    ∀ᶠ i in U.f, Pack (fun j => f j i) (fun j => (y j).base i)
      (fun j => (x j).m i) (fun j => (y j).m i) (z.m i) (a i) t e := by
  have u := dispatch gx gy gz gift (ha.mul_const _) thresh (ha.mul_const _) loss B
  filter_upwards [u, eventually_all.mpr gy, gz, year, bound, output] with i gi py pz yy bb v
  simp only [fun j => (left j).1, fun j => (left j).2] at gi
  obtain ⟨w,one⟩ := le_min_iff.mp yy.2.1
  refine gi.pack yy.1 hn w py pz (fun j => right j i) v ?_ ?_
  · exact (mul_le_of_le_one_left (div_nonneg ((g i).c.isRank.nonneg _) pz.le) one).trans bb
  · exact (add_le_add ((mul_le_mul_of_nonneg_left bb hn).trans yy.2.2) le_rfl).trans_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Parcel
