module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.HubAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Awning
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Digit.Late

/-!
# The cost of the incremental digit

As in MS wild-contact, use late sheets, here at honest finite positions.
Bound (and, at sufficient height, compute) the length of the intersection
against the digit using sheet representatives: the estimates in Late don't
depend on how many periods out, and taking the representative far out lets
us squeeze it between the two nearby digit prefixes.

Here this plays the role of the MS late-sheet identification. We just need the resulting sharp
intersection with the digit, not late subdivisions or their splitting.
We use directly the whole sheet profile for the particular shifted interval,
a prefix of the full sheet giving our representative. Thus as in
`two:a:pair` (late), the second side includes even the rest of the sheet
outside the arc corresponding to the given stack. We use a whole shifted
period and (unlike MS) a matched padding on the earlier side (see Late).
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Digit

open Packet Real Thick Fold Set Filter
open scoped Topology

lemma rectangle {I : Type} {n} {R : AR (n : I → ℝ)} {S : R.Stationary} {v : I} {X : R.C}
    (Q : R.Room S v X) (u w : Sb (R.gen X)) (a b : ℝ) :
    rk (Q.prism.strip 0 (b - a) u ⊓ Q.prism.strip 0 (b - a) w) - rk (shift (0 : Q) 0) =
      rk (R.sp v u a b ⊓ R.sp v w a b) := by
  have h := rk_shift (Q.prism.strip 0 (b - a) u ⊓ Q.prism.strip 0 (b - a) w) a
  rw [shift_inf, Q.prism.shift_strip, Q.prism.shift_strip, zero_add, sub_add_cancel,
    Q.prism_strip, Q.prism_strip, ← Q.lift_inf, Q.rk_lift, Q.mass] at h
  rw [shift_zero, Q.rk_zero]
  linarith only [h]

lemma charge {R : Type} [Lattice R] [Ranked R] (x : R) {y z} (h : y ≤ z) :
    rk (x ⊓ z) ≤ rk (x ⊓ y) + (rk z - rk y) := by
  have a : rk (x ⊔ y) ≤ rk (x ⊔ z) := rk_mono (sup_le_sup le_rfl h)
  linarith only [a, rk_sup_add_rk_inf x y, rk_sup_add_rk_inf x z]

/-- Recover exact intersection bounds for the middle of the squeezed path. -/
lemma squeeze {R : Type} [Lattice R] [Ranked R] {x : R} (d : ℝ → R) {v c k : ℝ} {H : Prop}
    (hv : v ∈ Ioo 0 1) (hm : Monotone d) (hr : ∀ f ∈ Icc 0 1, rk (d f) = c * f)
    (late : ∀ ε : ℝ, 0 < ε → 0 ≤ v - ε → v + ε ≤ 1 →
      ∃ y, d (v - ε) ≤ y ∧ y ≤ d (v + ε) ∧
        rk (x ⊓ y) ≤ k ∧ (H → k ≤ rk (x ⊓ y))) :
    rk (x ⊓ d v) ≤ k ∧ (H → k ≤ rk (x ⊓ d v)) := by
  have bounds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rk (x ⊓ d v) ≤ k + c * ε ∧
      (H → k ≤ rk (x ⊓ d v) + c * ε) := by
    filter_upwards [Ioo_mem_nhdsGT hv.1, Ioo_mem_nhdsGT (sub_pos.mpr hv.2)] with ε h g
    have f₀ := sub_nonneg.mpr h.2.le
    have f₁ : v + ε ≤ 1 := by linarith [g.2]
    have minus : v - ε ≤ v := sub_le_self _ h.1.le
    have plus : v ≤ v + ε := le_add_of_nonneg_right h.1.le
    obtain ⟨y, lo, hi, small, big⟩ := late ε h.1 f₀ f₁
    constructor
    · have a := charge x (hm minus)
      rw [hr v (Ioo_subset_Icc_self hv), hr _ ⟨f₀, minus.trans hv.2.le⟩] at a
      have z : rk (x ⊓ d (v - ε)) ≤ k :=
        le_trans (rk_mono (inf_le_inf le_rfl lo)) small
      linarith only [a, z]
    · intro ok
      have a := charge x (hm plus)
      rw [hr v (Ioo_subset_Icc_self hv), hr _ ⟨hv.1.le.trans plus, f₁⟩] at a
      have z : k ≤ rk (x ⊓ d (v + ε)) :=
        le_trans (big ok) (rk_mono (inf_le_inf le_rfl hi))
      linarith only [a, z]
  have lim (q : ℝ) : Tendsto (fun ε => q + c * ε) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).const_mul c).const_add q
  exact ⟨ge_of_tendsto (lim _) (bounds.mono fun _ h => h.1),
    fun ok => ge_of_tendsto (lim _) (bounds.mono fun _ h => h.2 ok)⟩

lemma shift_choice {ε L w : ℝ} (he : 0 < ε) (hL : 0 < L) (hw : 0 < w)
    (l T : ℝ) :
    ∃ j : ℕ, j ≠ 0 ∧ T ≤ ε * (w * exp (l + j * L)) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max 0 ((T / (ε * w) - l) / L))
  obtain ⟨h0, h⟩ := max_lt_iff.mp hj
  refine ⟨j, (Nat.cast_pos.mp h0).ne', ?_⟩
  rw [← mul_assoc, mul_comm]
  apply (div_le_iff₀ (mul_pos he hw)).mp
  linarith [(div_lt_iff₀ hL).mp h, Real.add_one_le_exp (l + j * L)]

variable {K P : GField} {r : Request K P} {D B l u : ℝ}
    {x : StepProfile K.G} {v : FinPlace P}

public lemma affordable {W : ℝ} (veil : (r.phase v).Veil l B x)
    (anchor : B * logPrime r.anchor ≤ D)
    (room : B * ((r.phase v).L / (r.phase v).e) ≤ W) :
    Admit r D x ∧ (r.phase v).cost x ≤ W := by
  have h := Chamber.fits veil le_rfl
  have nn : 0 ≤ logPrime r.anchor :=
    Real.log_nonneg (by exact_mod_cast r.anchor.prop.one_lt.le)
  exact ⟨fun t g => (mul_le_mul_of_nonneg_right (h.bound (r.label_valid v) t g) nn).trans anchor,
    (h.cost_le (r.label_valid v)).trans room⟩

variable {s : Press r} {Ω : Type} {A : Source s Ω D} {C : Chart A} {ν : Digits}

/-- For an arbitrary earlier veil, the cost against the digit of complementary
fraction. The late sheet is used via representatives in fixed windows; each
slope interval here is shifted by finitely many periods, not itself at infinity.
The overlap upper bound has no height hypothesis; the matching lower bound
holds past a threshold determined by the earlier veil. -/
public theorem complementary
    (hc : C.Law) (hn : FitsCut D ν)
    (hub : Hub r D (rest D ν) (A.rooms v (C.row ν)) (C.mark ν) (C.digit ν) (C.digits ν))
    (pos : 0 < B) (veil : (r.phase v).Veil l B x)
    (hu : u ∈ Icc l (l + (r.phase v).L))
    (hs : x.support ≤ Band.Ico l u)
    (anchor : B * logPrime r.anchor ≤ D)
    (room : B * ((r.phase v).L / (r.phase v).e) ≤ rest D ν)
    {t : ℝ} (ht : t ∈ Ioo 0 1) {a b : ℝ} (hab : a ≤ b) :
    let w := B * ((r.phase v).L / (r.phase v).e)
    let pay := t * (1 - t) * (w * x.cost)
    let loss := rk (A.ar.sp v (C.mark ν (x.scale t)) a b ⊓
      A.ar.sp v (C.digit ν v.p ((1 - t) * w)) a b)
    loss ≤ pay ∧ (w * exp u ≤ b - a → pay ≤ loss) := by
  intro w pay
  have T := sub_nonneg.mpr hab
  have hp := r.label_valid v
  have lpos : 0 < (r.phase v).L := lt_of_lt_of_le (by norm_num) hp.L_bound
  have pos' : 0 < w := mul_pos pos (div_pos lpos (Nat.cast_pos.mpr hp.e_pos))
  have ht' : 1 - t ∈ Ioo 0 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  refine squeeze (c := (b - a) * K.d * w)
    (fun f => A.ar.sp v (C.digit ν v.p (f * w)) a b) ht' ?_ ?_ ?_
  · exact fun _ _ h => A.ar.sp_mono v
      (hc.mono_digit hn _ (mul_le_mul_of_nonneg_right h pos'.le)) a b
  · intro f hf
    rw [A.ar.rk_sp, hc.len_digit hn,
      min_eq_right ((mul_le_of_le_one_left pos'.le hf.2).trans room),
      max_eq_left (mul_nonneg hf.1 pos'.le), max_eq_left T]
    ring
  intro ε he lo hi
  obtain ⟨j, hj, hT⟩ := shift_choice he lpos pos' l (b - a)
  obtain ⟨bend, law⟩ := hub.wedge
  obtain ⟨y, veil', full, -, small, big⟩ :=
    late hp hj (law pos.le anchor room) (Ioo_subset_Icc_self ht) T veil hu hs
  -- Match the whole later sheet to the digit in this window. It has
  -- moved far enough out to compare even with tolerance ε.
  have afford := affordable veil' anchor room
  have matchY := hub.own afford.1 pos.le full
    (l := l + j * (r.phase v).L)
    (fun {s g} h => (veil'.interval (show (s, g) ∈ y.support from h)).1) afford.2
  refine ⟨A.ar.sp v (C.mark ν (y.scale (1 - t))) a b, ?_, ?_, ?_⟩
  · exact (matchY _ _ lo (sub_le_self _ he.le) ht'.2.le a b
      (by rw [sub_sub_cancel]; exact hT)).2
  · exact (matchY _ _ ht'.1.le (le_add_of_nonneg_right he.le) hi a b
      (by rw [add_sub_cancel_left]; exact hT)).1
  · rw [← rectangle (A.rooms v _)]
    exact ⟨small, big⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Digit
