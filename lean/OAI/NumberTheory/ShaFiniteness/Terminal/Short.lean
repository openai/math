module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Link
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u

namespace Link
open Filter

private theorem area {R M : ℝ} (hR : 0 ≤ R) (w : ℝ → ℝ)
    (hw : Monotone w) (lo : ∀ t, 0 ≤ w t) (hi : ∀ t, w t ≤ M)
    {f : ℝ → ℝ} (hf : Integrable f) (h : ∀ t, |f t| ≤ w t - w (t-R)) :
    |∫ t, f t| ≤ R * M := by
  refine (abs_integral_le_integral_abs).trans ?_
  have hl := tendsto_setIntegral_of_monotone (s := fun a : ℝ => Ioc (-a) a)
    (fun _ => measurableSet_Ioc) (fun _ _ hab => Ioc_subset_Ioc (neg_le_neg hab) hab)
    hf.abs.integrableOn
  have he : (⋃ a : ℝ, Ioc (-a) a) = univ := eq_univ_iff_forall.mpr fun x =>
    mem_iUnion.mpr ⟨|x| + 1, by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
  rw [he, setIntegral_univ] at hl

  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  have e : -a ≤ a := by linarith
  rw [← intervalIntegral.integral_of_le e]
  have i {s t} : IntervalIntegrable w volume s t := hw.intervalIntegrable
  have j : IntervalIntegrable (fun t => w (t - R)) volume (-a) a :=
    Monotone.intervalIntegrable (fun _ _ h => hw (by gcongr))
  apply (intervalIntegral.integral_mono e hf.abs.intervalIntegrable (i.sub j) h).trans
  rw [intervalIntegral.integral_sub i j, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm i i i,
    intervalIntegral.integral_symm _ (-a), intervalIntegral.integral_symm _ a]
  have l : 0 ≤ ∫ t in -a - R..-a, w t :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => lo _)
  have u : (∫ t in a-R..a, w t) ≤ ∫ _t in a-R..a, M :=
    intervalIntegral.integral_mono (by linarith) i intervalIntegrable_const hi
  rw [intervalIntegral.integral_const, smul_eq_mul] at u
  linarith

variable {L : Type u} [RankLat L] {D : Set L} {p : Link D}
variable {a b c d a' b' : L}

/-- Potential as the free pair increases. -/
private theorem fell (hc : c ∈ D) (hd : d ∈ D) (h : p.Free a b) :
    p.fee (a ⊔ c) (b ⊔ d) ≤ p.fee c d := by
  linarith [p.submod h.left h.right hc hd, h.zero, p.nonneg
    (p.lattice.infClosed h.left hc) (p.lattice.infClosed h.right hd)]


private theorem inc (c : L) (ha : a ≤ a') :
    len (a' ⊓ c) - len (a ⊓ c) = len (a' ⊓ (a ⊔ c)) - len a := by
  have h := len_val a' (a ⊔ c)
  rw [← sup_assoc, sup_eq_left.mpr ha] at h
  linarith [len_val a' c, len_val a c]

private theorem drop (hc : c ∈ D) (hd : d ∈ D)
    (h : p.Free a b) (h' : p.Free a' b') (ha : a ≤ a') (hb : b ≤ b') :
    |(len (a' ⊓ c) - len (a ⊓ c)) - (len (b' ⊓ d) - len (b ⊓ d))| ≤
    p.fee (a ⊔ c) (b ⊔ d) - p.fee (a' ⊔ c) (b' ⊔ d) := by
  rw [inc _ ha, inc _ hb, h.len_eq, sub_sub_sub_cancel_right]
  have i := p.lattice.supClosed h.left hc
  have j := p.lattice.supClosed h.right hd
  apply (p.bound (p.lattice.infClosed h'.left i) (p.lattice.infClosed h'.right j)).trans
  have k := p.submod h'.left h'.right i j
  rw [← sup_assoc, sup_eq_left.mpr ha, ← sup_assoc, sup_eq_left.mpr hb, h'.zero] at k
  linarith


private theorem falls (hc : c ∈ D) (hd : d ∈ D)
    (h : p.Free a b) (h' : p.Free a' b') (ha : a ≤ a') (hb : b ≤ b') :
    p.fee (a' ⊔ c) (b' ⊔ d) ≤ p.fee (a ⊔ c) (b ⊔ d) :=
  sub_nonneg.mp ((abs_nonneg _).trans (drop hc hd h h' ha hb))

variable [FlagTheory.{u}] {x y x' y' : F L} {R : ℝ}

/-- A short step in the matched locus. -/
structure Short (p : Link D) (x y x' y' : F L) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  start : p.Match x y
  stop : p.Match x' y'
  left : x' ∈ Icc x (shift x R)
  right : y' ∈ Icc y (shift y R)

private def tile (x z : F L) : ℝ → ℝ := layer (fun U => pair (ind U) z) x

private theorem quad (x z x' z' y w y' w' : F L) :
    (pair x' z' - pair x z) - (pair y' w' - pair y w) =
      ∫ t, (tile x' z' t - tile x z t) - (tile y' w' t - tile y w t) := by
  unfold tile
  rw [integral_sub ((integrable_layer_pair ..).sub' (integrable_layer_pair ..))
    ((integrable_layer_pair ..).sub' (integrable_layer_pair ..)),
    integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..),
    integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..)]
  simp only [integral_layer_pair]


private theorem quad_int (x z x' z' y w y' w' : F L) :
    Integrable (fun t => (tile x' z' t - tile x z t) - (tile y' w' t - tile y w t)) :=
  ((integrable_layer_pair ..).sub (integrable_layer_pair ..)).sub
    ((integrable_layer_pair ..).sub (integrable_layer_pair ..))

theorem Short.indicator (s : p.Short x y x' y' R) (hc : c ∈ D) (hd : d ∈ D) :
    |(pair (ind c) x' - pair (ind c) x) - (pair (ind d) y' - pair (ind d) y)| ≤
    R * p.fee c d := by
  rw [pair_comm _ x', pair_comm _ x, pair_comm _ y', pair_comm _ y, quad]
  refine area s.nonneg (fun t => p.fee (cut x t ⊔ c) (cut y t ⊔ d)) ?_ ?_ ?_ (quad_int ..) ?_
  · intro r t h
    exact falls hc hd (s.start t) (s.start r) (antitone_cut x h) (antitone_cut y h)
  · exact fun t => p.nonneg (p.lattice.supClosed (s.start t).left hc)
      (p.lattice.supClosed (s.start t).right hd)
  · exact fun t => fell hc hd (s.start t)
  intro t
  simp only [tile, layer, pair_ind, sub_sub_sub_cancel_right]
  apply (drop hc hd (s.start t) (s.stop t)
    (le_iff_cut.mp s.left.1 t) (le_iff_cut.mp s.right.1 t)).trans
  refine sub_le_sub le_rfl (falls hc hd (s.stop t) (s.start (t-R)) ?_ ?_) <;> rw [← cut_shift]
  · exact le_iff_cut.mp s.left.2 t
  · exact le_iff_cut.mp s.right.2 t


theorem Short.bound (s : p.Short x y x' y' R)
    {z w : F L} (hz : SimpleOn D z) (hw : SimpleOn D w) :
    |(pair z x' - pair z x) - (pair w y' - pair w y)| ≤ R * p.cost z w := by
  rw [quad, cost, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (quad_int ..).abs
    ((hz.simple.integrable₂ hw.simple p.bot p.top).const_mul R) ?_
  intro t
  have e (v : F L) : pair (anchor 1) v = len v := by rw [pair_comm, pair_anchor, one_mul]
  simp only [tile, layer, ind_top, e, s.start.len_eq, s.stop.len_eq]
  apply le_of_eq_of_le _ (s.indicator (hz.mem t) (hw.mem t))
  congr 1
  ring

end Link
end Terminal
end OAI.NumberTheory.ShaFiniteness
