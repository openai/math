module

public import OAI.NumberTheory.ShaFiniteness.Tape.Kit
public import OAI.NumberTheory.ShaFiniteness.Tape.Upper

/-!
# The HN theorem

At this point `Generation` describes the scalar module generated at a width,
and `Trend` prices the asymptote of the constrained section profile (using
the local theory).

* The slopes from `Generation` bound profile increments so the asymptote
  is a minorant. Its hypograph condition is closed: we can write it
  as section length inequalities at every width, and the sections vary
  upper semicontinuously just from preservation of descending limits.
* Generation at width `s` of the full solution module gives, by its
  exact affine growth, a cut whose asymptote touches at `s`.
* The modified grade inequality now follows from section linear algebra.
  So the cut optimization problem is supermodular as required by
  `Delay`, giving a greatest optimizer and right continuity.
* Stability of this optimizer under operations: the grade inequality
  takes care of propagation to a greater or equal threshold if the
  operation's cost fits in the threshold difference. For pure spectator
  operators, radix allows decomposition into small-cost operators times
  scalars, which gives propagation for arbitrarily small threshold increase,
  hence stability at the exact threshold by right continuity.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR Stage.Obj Filter Topology

variable {D : Script} {S : Square D} (t : Tape S)
variable {X Y : t.Cut} {B : t.Hist} {f : D.R} {s w : ℝ}

open scoped Proof

variable [t.Register] [t.Solutions]

theorem len_sec_le' [t.Generation] (B X) {a b} (hab : a ≤ b) :
    len (t.sec B X b) ≤ len (t.sec B X a) + (b - a) * len X := by
  have h : t.span (t.sec B X) b ≤ X :=
    (t.generic_mono (((t.module_sec B X).gen_le b).trans
      (t.sec_le_sat B X))).trans (t.generic_sat_le X)
  linear_combination t.len_support (t.module_sec B X) (t.prefixClosed_sec B X) b a +
    mul_le_mul_of_nonneg_left (len_mono h) (sub_nonneg.mpr hab)

variable [t.Trend]

theorem deg_grade' (hf : f.Good D.n) (hB : B.On (t.Stable f))
    (hX : t.Small X) (hY : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deg B X + t.deg B Y ≤ t.deg B K + t.deg B I + f.cost D.n * (len I - len Y) := by
  obtain ⟨hk, hi⟩ := t.small_grade hf hX hY
  have ha : Tendsto (fun w => w + f.cost D.n) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine le_of_tendsto_of_tendsto'
    ((Trend.sec_growth B hX).add ((Trend.sec_growth B hY).comp ha))
    (((Trend.sec_growth B hk).add ((Trend.sec_growth B hi).comp ha)).add_const _) (fun w => ?_)
  have h := (le_add_of_nonneg_right (gap_nonneg ..)).trans_eq
    (t.grade_deficit (t.sec B) f X Y w (f.cost D.n)
      (t.sec_kernel hf hB le_rfl X Y)
      (sup_le (t.map_sec_le hf hB le_rfl le_sup_left) (t.sec_mono B le_sup_right _)))
  dsimp only [Function.comp_apply]
  unfold deficit at h
  linear_combination h

variable [t.Generation]

namespace Proof

scoped instance profiles : t.Profiles where
  len_sec_le B X _ := t.len_sec_le' B X
  sec_growth := Trend.sec_growth
  cheap_top := t.cheap_top'
  cheap_bot := t.cheap_bot'
  small_map hf _ := t.small_map' hf
  small_comap hf _ := t.small_comap' hf
  deg_grade h _ hB _ _ := t.deg_grade' h hB

end Proof

theorem le_deg_of_growth {r : ℝ} (h : ∀ᶠ w in atTop, r + w * len X ≤ len (t.sec B X w)) :
    t.Small X ∧ r ≤ t.deg B X := by
  have hx : t.Small X := t.small_eventually (r := -r) (h.mono fun w hw => by
    unfold defect deficit
    linarith [len_mono (t.sec_le_sat B X w)])
  exact ⟨hx, ge_of_tendsto (t.sec_growth B hx) (h.mono fun _ hw => le_sub_iff_add_le.mpr hw)⟩

theorem closed_delay (B) : IsClosed {z : t.Cut × ℝ | t.Small z.1 ∧ z.2 ≤ t.deg B z.1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u z h k
  refine t.le_deg_of_growth (.of_forall fun w => ?_)
  rw [← zero_add (len (t.sec ..))]
  exact le_of_tendsto_of_tendsto' (k.snd_nhds.add (k.fst_nhds.len.const_mul w))
    ((t.tendsto_sec_gap B w k.fst_nhds).add_const _)
    (fun i => ((add_le_add_left (h i).2 _).trans (t.le_len_sec B (h i).1 w)).trans
      (sub_le_iff_le_add.mp (sub_le_gap ..)))

theorem opt_span' (B s) : t.Opt B s (t.span (t.sol B) s) := by
  have h : S.gen (t.sol B) s ≤ t.sec B (t.span (t.sol B) s) :=
    fun w => le_inf (t.gen_le (t.module_sol B) s w)
      (t.le_sat (S.module_gen _ _) (S.neutral_gen (t.neutral_sol B s)) le_rfl w)
  obtain ⟨hx, hx'⟩ := t.le_deg_of_growth (r := len (t.sol B s) - s * len (t.span (t.sol B) s))
    ((eventually_ge_atTop s).mono fun w hw => le_trans (by
      rw [t.len_gen (t.module_sol B) (t.prefixClosed_sol B) hw]
      exact le_of_eq (by ring)) (len_mono (h w)))
  exact ⟨hx, (t.le_len_sol B hx s).antisymm (sub_le_iff_le_add.mp hx')⟩

theorem delay_good' (B) : (t.delay B).Good where
  sup := t.small_sup'
  inf := t.small_inf'
  super h k := by
    have hb : B.On (t.Stable 1) := fun _ _ => t.stable_one _
    simpa [delay, t.act_one] using t.deg_grade Op.good_one hb h k
  closed := t.closed_delay B
  bound h := t.le_len_sol B h
  attain s := ⟨_, t.opt_span' B s⟩

theorem propagate (hf : f.Good D.n) (hB : B.On (t.Stable f)) (hw : f.cost D.n ≤ w - s) :
    (t.act f).map (t.hn B s) ≤ t.hn B w := by
  have hs : t.Opt B s (t.hn B s) := (t.delay_good' B).opt_leader s
  have hu : t.Opt B w (t.hn B w) := (t.delay_good' B).opt_leader w
  obtain ⟨hk, hi⟩ := t.small_grade hf hs.small hu.small
  apply le_sup_left.trans
  apply Opt.le_hn
  refine ⟨hi, (t.le_len_sol _ hi w).antisymm ?_⟩
  have e := (t.act f).gap_map (t.hn B s) (t.hn B w)
  have g := mul_le_mul_of_nonneg_right hw
    (gap_nonneg ((t.act f).map (t.hn B s)) (t.hn B w))
  rw [gap_eq_sup] at e g
  rw [gap_eq] at e
  linear_combination t.deg_grade hf hB hs.small hu.small + g +
    t.le_len_sol B hk s - hs.eq - hu.eq - s * e

theorem propagate_pure (hB : B.On t.Sp) (hw : s < w) (hf : f.Good D.n) (hp : f.Pure) :
    (t.act f).map (t.hn B s) ≤ t.hn B w := by
  have h := sub_pos.mpr hw
  obtain ⟨n, hn⟩ : ∃ n : ℕ, f.cost D.n ≤ n * (w-s) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (f.cost D.n / (w-s))
    exact ⟨n, (div_le_iff₀ h).mp hn.le⟩
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hn
    exact t.propagate hf (fun _ hm => hB _ hm hf hp) (hn.trans h.le)
  | succ n ih =>
    let q : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] at hn
    obtain ⟨a, b, e, ha, hb, hca, hcb, hla, hlb⟩ :=
      hf.radix q h.le (mul_nonneg n.cast_nonneg h.le) hn
    have hr : (Op.qpow D.n q (w-s) : D.R).Rat D.n := (Op.good_qpow D.n q h.le).rat
    rw [e, t.act_add ha.rat (hr.mul hb.rat), t.act_mul hr hb.rat]
    refine Hom.add_map_le (t.propagate ha (fun _ hm => hB _ hm ha (hla.pure hp)) hca) ?_
    rw [Hom.mul_map]
    have hu : t.Opt B w (t.hn B w) := (t.delay_good' B).opt_leader w
    exact (Hom.map_mono _ (ih hb (hlb.pure hp) hcb)).trans
      (t.stable_scalar hr (Op.scalar_qpow ..) hu.small.adm)

namespace Proof

scoped instance hnTheory : t.HN where
  delay_good := t.delay_good'
  opt_span := t.opt_span'
  sp_hn {B} hB s _ hf hp :=
    ge_of_tendsto ((t.delay_good' B).right s)
      (eventually_mem_nhdsWithin.mono fun _ hw => t.propagate_pure hB hw hf hp)
  stable_hn hf hz _ hB s := t.propagate hf hB (by simpa)
  close_history := Trend.close_history

end Proof
end OAI.NumberTheory.ShaFiniteness.Tape
