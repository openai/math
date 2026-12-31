module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Plains

/-!
# The sweep margin on an avenue

Strictness in the fee cap (and hub clearance) gives slack.
A unary billed pose is reachable, starting at a zero-bill pose,
using speeds with positive fee and themselves strictly below
their cap. They need not use all colors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Tide Filter
open scoped Topology

/-- Strict speed range. -/
structure Speed (F : Face) (a : ℚ) (x : Qty) (b : ℚ) : Prop where
  white : F.White x
  pos : 0 < b
  lt : b < XP.cap F a x

variable {F G H : Face} {wide : Qty → Prop} {p : Bay F} {q : Bay G}
variable {x : Qty} {a b : ℚ}

lemma Speed.live (h : Speed F a x b) : XP.Live F a x b :=
  ⟨h.white,h.pos.le,h.lt.le⟩

lemma Speed.scale (h : Speed F a x b) (t : ℚ) (pos : 0 < t) :
    Speed F a (t • x) (t * b) := by
  refine ⟨⟨fun i m => by simp [h.white.supports _ m],
    fun _ => mul_nonneg pos.le (h.white.nonneg _), fun i m => ?_⟩, mul_pos pos h.pos,?_⟩
  · obtain ⟨k,u⟩ := h.white.positive _ m
    exact ⟨_,mul_pos pos u⟩
  simpa [XP.cap, ← Finset.mul_sum, mul_left_comm] using mul_lt_mul_of_pos_left h.lt pos

/-- The hub advance. -/
def deposit (p : Bay F) (r : ℚ) : Qty := Pi.single p.hub r

lemma deposit_support (h : p.Sound) (r : ℚ) : F.supports (deposit p r) :=
  fun i ne => Pi.single_eq_of_ne (fun (eq : i = p.hub) => ne (eq.symm ▸ h.mem)) _

lemma deposit_wide (h : p.Sound) {r : ℚ} (pay : p.bound < r) :
    p.Wide (deposit p r) := by
  refine bay_wide h (deposit_support h _) ?_ (by simpa [deposit])
  have := (Rat.cast_pos.mp (h.nonneg.trans_lt pay)).le
  intro i
  by_cases e : i = p.hub <;> simp [deposit,e,this]

lemma deposit_remains (h : p.Sound) (wx : p.Wide x) {r : ℚ} (left : r < x p.hub) :
    F.White (x - deposit p r) := by
  refine ⟨fun i m => by simp [wx.1.supports _ m, deposit_support h r i m],?_,?_⟩
  · intro i
    by_cases e : i = p.hub
    · simpa [deposit,e] using left.le
    · simpa [deposit,e] using wx.1.nonneg i
  rw [h.slots]
  intro r' mem
  rw [Finset.mem_singleton.mp mem]
  refine ⟨p.hub.2,?_⟩
  simpa [deposit]

lemma cap_remains (h : p.Sound) (x : Qty) (a r : ℚ) :
    XP.cap F a (x - deposit p r) = XP.cap F a x - a * r := by
  simp [XP.cap, Finset.sum_sub_distrib, deposit, Pi.single_apply, h.mem, mul_sub]


lemma Aim.slack (aim : Aim p.Wide p a x b) (h : p.Sound) (pos : 0 < a) :
    ∃ r : ℚ, p.bound < r ∧ r < x p.hub ∧ b < XP.cap F a (x - deposit p r) := by
  have u := lt_min aim.wide.2 ((lt_div_iff₀' (Rat.cast_pos.mpr pos)).mpr
    (lt_sub_comm.mp aim.lt))
  obtain ⟨r,pay,u⟩ := exists_rat_btwn u
  refine ⟨r,pay,Rat.cast_lt.mp (lt_min_iff.mp u).1,?_⟩
  have m := (lt_div_iff₀' (Rat.cast_pos.mpr pos)).mp (lt_min_iff.mp u).2
  rw [cap_remains h]
  exact Rat.cast_lt (K := ℝ) |>.mp (by rw [Rat.cast_sub,Rat.cast_mul]; exact lt_sub_comm.mp m)

lemma Aim.after (aim : Aim p.Wide p a x b) (h : p.Sound) (pos : 0 < a)
    {r : ℚ} (pay : (r : ℝ) ≤ p.bound) :
    XP.Live F a (x - deposit p r) b :=
  ⟨deposit_remains h aim.wide (Rat.cast_lt.mp (pay.trans_lt aim.wide.2)), aim.nonneg,
    by
      rw [cap_remains h]
      apply Rat.cast_le (K := ℝ) |>.mp
      rw [Rat.cast_sub, Rat.cast_mul]
      exact aim.lt.le.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left pay (Rat.cast_pos.mpr pos).le) _)⟩

private lemma Speed.partition (h : Speed F a x b) {b₀ : ℚ} (l : b₀ < b) (d : ℕ) :
    ∃ (u : Qty) (g : ℚ) (k : ℕ),
      Speed F a u g ∧ x = k • u ∧ b = k • g ∧ b₀ ≤ (k-d) • g := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d : ℚ) ((d : ℚ) * b / (b - b₀)))
  obtain ⟨kd,hk⟩ := max_lt_iff.mp hk
  have pos : (0:ℚ) < k := (Nat.cast_nonneg d).trans_lt kd
  refine ⟨_,_,k,h.scale _ (inv_pos.mpr pos), ?_, ?_, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
  · rw [nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ pos.ne', one_mul]
  · rw [nsmul_eq_mul,Nat.cast_sub (Nat.cast_lt.mp kd).le,← div_eq_inv_mul,mul_div_assoc',
      le_div_iff₀ pos]
    linarith [(div_lt_iff₀ (sub_pos.mpr l)).mp hk]

lemma Aim.exit (aim : Aim p.Wide p a x b) (h : p.Sound) (pos : 0 < a) (d : ℕ) :
    ∃ᶠ b' in 𝓝 b, ∃ (y u : Qty) (g : ℚ) (k : ℕ),
      p.Wide y ∧ Speed F a u g ∧ x = y + k • u ∧ b' = k • g ∧ b ≤ (k-d) • g := by
  obtain ⟨r,pay,left,room⟩ := aim.slack h pos
  refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds (s := Set.Ioi b))
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds room)] with b' lo hi
  have s : Speed F a (x - deposit p r) b' :=
    ⟨deposit_remains h aim.wide left, aim.nonneg.trans_lt lo,hi⟩
  obtain ⟨u,g,k,sd,v,f,lag⟩ := s.partition lo d
  exact ⟨_,u,g,k,deposit_wide h pay,sd,(sub_eq_iff_eq_add'.mp v),f,lag⟩

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {U : UFrame I} {l : Lamps M} {Z : Type} {w : Wage U l Z}
variable {pitch : Qty → ℚ → Prop}

/-- Margin sufficient for the sweep whenever speeds are covered. -/
theorem Avenue.headStart (pair : Avenue H wide p q)
    (poses : w.pose = Aim wide p a)
    (pos : 0 < a) (inc : ∀ u g, Speed F a u g → pitch u g) (d) :
    w.HeadStart pitch d := by
  intro x b aim
  rw [poses] at aim
  apply ((aim.project pair).exit pair.run pos d).mono
  rintro b' ⟨y,u,g,k,wy,sd,e,f,lag⟩
  have side := pair.symm.project aim.wide
  refine ⟨y + x.onSlots (lane q),u,g,k,inc _ _ sd,?_,?_,f,lag⟩
  · rw [poses]
    exact pair.zero (pair.sum wy side) pos
  · calc
      x = x.onSlots (lane p) + x.onSlots (lane q) :=
        (pair.recombine (pair.white aim.wide).supports).symm
      _ = _ := by rw [e, add_right_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
