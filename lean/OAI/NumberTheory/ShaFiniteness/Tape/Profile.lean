module

public import OAI.NumberTheory.ShaFiniteness.Tape.Section
public import OAI.NumberTheory.ShaFiniteness.Tape.LossAPI

/-!
# Section profiles and optimization

An optimizer at `s` has all solution sections to the left of `s`; to the right, its section
profile equals its affine asymptote.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR Stage.Obj Filter Topology

variable {D : Script} {S : Square D} (t : Tape S)
variable {B : t.Hist} {X Y : t.Cut} {s w : ℝ}

section Bound
variable [t.Profiles]

theorem le_len_sec (B) (h : t.Small X) (w) :
    t.deg B X + w * len X ≤ len (t.sec B X w) := by
  rw [← le_sub_iff_add_le]
  apply le_of_tendsto (t.sec_growth B h)
  filter_upwards [eventually_ge_atTop w] with v hv
  linarith [t.len_sec_le B h hv]

theorem le_len_sol (B) (h : t.Small X) (w) :
    t.deg B X + w * len X ≤ len (t.sol B w) :=
  (t.le_len_sec B h w).trans (len_mono (t.sec_le_sol ..))

end Bound

variable {t}

theorem Opt.small (h : t.Opt B s X) : t.Small X := h.1

theorem Opt.eq (h : t.Opt B s X) : t.deg B X + s * len X = len (t.sol B s) := h.2

theorem Opt.le_hn (h : t.Opt B s X) : X ≤ t.hn B s :=
  Delay.Good.le_leader (D := t.delay B) h

variable (t) [t.Valid]

theorem opt_hn (B s) : t.Opt B s (t.hn B s) := (t.delay_good B).opt_leader s

theorem small_hn (B s) : t.Small (t.hn B s) := (t.opt_hn B s).small

theorem hn_mono (B) : Monotone (t.hn B) := (t.delay_good B).mono

variable {t}

namespace Opt

theorem len_sec (h : t.Opt B s X) (hw : s ≤ w) :
    len (t.sec B X w) = t.deg B X + w * len X := by
  refine le_antisymm ((t.len_sec_le B h.small hw).trans ?_) (t.le_len_sec B h.small w)
  linarith [len_mono (t.sec_le_sol B X s), h.eq]

theorem sec_eq (h : t.Opt B s X) (hw : w ≤ s) : t.sec B X w = t.sol B w := by
  have hs : t.sec B X s = t.sol B s :=
    eq_of_len_eq (t.sec_le_sol ..) ((h.len_sec le_rfl).trans h.eq)
  rw [← t.prefixClosed_sec B X hw,hs,t.prefixClosed_sol B hw]

theorem sol_le_sat (h : t.Opt B s X) (hw : w ≤ s) : t.sol B w ≤ t.sat X w :=
  h.sec_eq hw ▸ t.sec_le_sat B X w

/-- `span` selects the least optimizer. -/
theorem span_le (h : t.Opt B s X) : t.span (t.sol B) s ≤ X :=
  (t.span_le_iff_of_small _ _ h.small).mpr (h.sol_le_sat le_rfl)

theorem mono (h : t.Opt B s X) (k : t.Opt B w Y) (hw : s < w) : X ≤ Y :=
  (t.delay_good B).opt_mono h k hw

theorem hn_le (h : t.Opt B s X) (hw : w < s) : t.hn B w ≤ X :=
  (t.opt_hn B w).mono h hw

end Opt

variable (t)

theorem sol_growth (B) :
    Tendsto (fun w => len (t.sol B w) - w) atTop (𝓝 (t.deg B ⊤)) := by
  simpa only [sec_top,t.len_top,mul_one] using t.sec_growth B t.small_top

theorem len_sol (B : t.Hist) (hw : B.cost ≤ w) : len (t.sol B w) = t.deg B ⊤ + w := by
  simpa only [sec_top,t.len_top,mul_one] using (t.opt_top B).len_sec hw

theorem len_sol_le (B) {a b} (hab : a ≤ b) :
    len (t.sol B b) ≤ len (t.sol B a) + (b - a) := by
  simpa only [sec_top,t.len_top,mul_one] using t.len_sec_le B t.small_top hab

theorem continuous_sol_length (B) : Continuous (fun w => len (t.sol B w)) := by
  have : LipschitzWith 1 (fun w => len (t.sol B w)) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    wlog h : a ≤ b generalizing a b
    · rw [dist_comm,dist_comm a]
      exact this b a (le_of_not_ge h)
    rw [NNReal.coe_one,one_mul,dist_comm,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ((t.module_sol B).len_mono h)),
      dist_comm a,Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [t.len_sol_le B h]
  exact this.continuous

theorem generic_sec (B) (h : t.Small X) : t.generic (t.sec B X) = X := by
  refine eq_of_len_eq ((t.generic_mono (t.sec_le_sat B X)).trans (t.generic_sat_le X)) ?_
  refine le_antisymm (len_mono ((t.generic_mono (t.sec_le_sat B X)).trans (t.generic_sat_le X))) ?_
  by_contra! k
  obtain ⟨w,hw⟩ := exists_gt (max 0 (-t.deg B X / (len X - len (t.generic (t.sec B X)))))
  obtain ⟨hw,hk⟩ := max_lt_iff.mp hw
  linarith [(div_lt_iff₀ (sub_pos.mpr k)).mp hk,t.le_len_sec B h w,
    t.len_le_generic (t.module_sec B X) hw.le]

theorem generic_sol (B) : t.generic (t.sol B) = ⊤ := by
  simpa using t.generic_sec B t.small_top

/-! ## Gate equivariance -/

theorem deg_motion (g B) (h : t.Small X) :
    t.deg (B.instCut (t.motion g)) (t.motion g X) = t.deg B X := by
  refine tendsto_nhds_unique (t.sec_growth _ (h.motion g)) ?_
  simp_rw [t.sec_motion, (t.motion g).len_eq, (S.sendMotion _ g).len_eq]
  exact t.sec_growth B h

theorem ht_motion (g) (h : t.Small X) : t.ht (t.motion g X) = t.ht X := by
  simpa using t.deg_motion g [] h

variable {t}

theorem Opt.motion (h : t.Opt B s X) (g) :
    t.Opt (B.instCut (t.motion g)) s (t.motion g X) :=
  ⟨h.small.motion g, by rw [t.deg_motion _ _ h.small, (t.motion g).len_eq, h.eq, t.sol_motion,
    (S.sendMotion _ _).len_eq]⟩

variable (t)

theorem hn_right (B s) : Tendsto (t.hn B) (𝓝[>] s) (𝓝 (t.hn B s)) :=
  (t.delay_good B).right s

theorem opt_tendsto {f : ℝ → t.Cut} (h : ∀ r, s < r → t.Opt B r (f r)) :
    Tendsto f (𝓝[>] s) (𝓝 (t.hn B s)) :=
  ((t.delay_good B).right_limit h).2

theorem span_tendsto (B s) :
    Tendsto (t.span (t.sol B)) (𝓝[>] s) (𝓝 (t.hn B s)) :=
  t.opt_tendsto (fun r _ => t.opt_span B r)

theorem hn_motion (g B s) : t.hn (B.instCut (t.motion g)) s = t.motion g (t.hn B s) :=
  tendsto_nhds_unique
    (t.opt_tendsto (f := t.motion g ∘ t.hn B) (fun r _ => (t.opt_hn B r).motion g))
    (((t.act (Op.gate g)).continuous_map.tendsto _).comp (t.hn_right B s))

end OAI.NumberTheory.ShaFiniteness.Tape
