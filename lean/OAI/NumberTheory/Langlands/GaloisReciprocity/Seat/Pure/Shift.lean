module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure.Transport

import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps
import OAI.Combinatorics.Langlands.GapInf

/-!
# Shift bound

Shift by a scalar slot F (or compare any two drives carried with
an F-shift and having the appropriate means). This translates
the rank profile exactly; it also preserves the full overlap
rate, which will be used to compare reactions.

The key estimate uses the control rectangles. A multiplier of
bounded codimension must cross many left exits near full size,
so its tensor product with any right cut still has rich rank
through the wall. High shifted multipliers work, letting us apply
both straight and shifted transport of high cuts in parallel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure

open CategoryTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} [Compatible R]
variable {S : Seat R K} {P : S.Peeler} {C : R.Bundle}
variable {A A' L : Profile K.G} {B B' : S.Ink C}


open Seam

variable {d e : ℝ} {M : S.Seam d e} {F : Profile K.G}

/-! ### Gap through a family of rectangles -/

section
variable {T : Ac} [Abel T] [Measured T] {X Y : T}

omit [Measured T] in
private lemma crushed (u : Sb X) : u.proj.push u = ⊥ := by
  rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]

private lemma proj_rank (x u : Sb X) : rk (u.proj.push x) = gap x u := by
  simpa only [Mor.pull_bot, Sb.ker_proj, gap, inf_bot_eq, Sb.rk_bot, sub_zero]
    using Mor.gap_gc u.proj x ⊥

variable [Tensor T] [TensorMeasured T]

private lemma box (x u : Sb X) (y v : Sb Y) :
    gap x u * gap y v ≤ gap (x.tensor y) (u.tensor ⊤ ⊔ Sb.tensor ⊤ v) := by
  refine le_trans ?_ (Mor.gap_push (u.proj ⊗ₐ v.proj) ..)
  rw [Mor.push_sup, Sb.push_tensor, Sb.push_tensor, Sb.push_tensor, crushed, crushed,
    Sb.bot_tensor, Sb.tensor_bot, sup_bot_eq,
    ← proj_rank x, ← proj_rank y, gap, inf_bot_eq, Sb.rk_bot, sub_zero,
    Sb.rk_tensor]

omit [Tensor T] [TensorMeasured T] in
private lemma split_gap (c a b : Sb X) (h : a ≤ b) :
    gap c a = gap c b + gap (c ⊓ b) a := by
  rw [gap, gap, gap, inf_assoc, inf_eq_right.mpr h]
  ring

/-- Triangular charging of the right exits. At each step force
a contribution outside one box-kernel and continue within. -/
private theorem boxes (x : Sb X) (y : Sb Y) (D : Sb (X ⊗ₒ Y))
    (u : ℕ → Sb X) (v : ℕ → Sb Y)
    (h : ∀ i, D ≤ (u i).tensor ⊤ ⊔ Sb.tensor ⊤ (v i))
    (b : ℝ) (I : Finset ℕ) (hb : ∀ i ∈ I, b ≤ gap x (u i)) :
    b * gap y (I.inf v) ≤ gap (x.tensor y) D := by
  induction I using Finset.induction_on generalizing y with
  | empty =>
    rw [Finset.inf_empty, gap_eq_zero.mpr le_top, mul_zero]
    apply gap_nonneg
  | @insert i I _ ih =>
    rw [Finset.inf_insert, split_gap y _ _ inf_le_left,
      show gap (y ⊓ v i) (v i ⊓ I.inf v) = gap (y ⊓ v i) (I.inf v) by
        simp only [gap]; rw [inf_assoc, ← inf_assoc (v i), inf_idem, ← inf_assoc],
      mul_add, split_gap _ _ _ (h i)]
    refine add_le_add ((mul_le_mul_of_nonneg_right (hb i (by simp)) (gap_nonneg ..)).trans
      (box ..)) ((ih _ (fun j hj => hb j (by simp [hj]))).trans ?_)
    exact gap_mono_left (le_inf (Sb.tensor_mono le_rfl inf_le_left)
      ((Sb.tensor_mono le_top inf_le_right).trans le_sup_right)) _

private lemma cylinder_inf (I : Finset ℕ) (v : ℕ → Sb X) :
    I.inf (fun i => (v i).tensor (⊤ : Sb Y)) = (I.inf v).tensor ⊤ := by
  simp only [Sb.tensor_top]
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I _ ih => rw [Finset.inf_insert, Finset.inf_insert, ih, (tRight_exact Y).sub_inf]

end

namespace Frame

open Combinatorics.Langlands

variable (h : Frame M)
include h

variable {z : (S.t.T d).Cut} {c : ℝ}

/-- If z misses only c of the straight multiplier, among the
left exits it must exit often at proportion at least 1−c/(d−e).
No uniformity in the seams of the separating numbers is required. -/
private theorem rich (G : M.Controls) (he : e < d)
    (hz : gap (M.multiplier 0) z ≤ c) :
    {i | M.m * (1 - c/(d-e)) ≤ gap z (G.left i)}.Infinite := by
  have hf := sub_pos.mpr he
  have hm := h.valid.pos
  have ha := div_pos hf hm
  intro hbad
  obtain ⟨I,hI,hn⟩ := hbad.infinite_compl.exists_subset_card_eq ⌈(d-e)/M.m⌉₊
  have h₁ : d-e ≤ I.card * M.m := by
    rw [hn, ← div_le_iff₀ hm]
    apply Nat.le_ceil
  have h₂ : ↑I.card * M.m ≤ d-e + M.m := by
    rw [hn, ← le_div_iff₀ hm, add_div, div_self hm.ne']
    exact (Nat.ceil_lt_add_one ha.le).le
  have h₃ := mul_le_mul_of_nonneg_right h₁
    (div_nonneg ((gap_nonneg ..).trans hz) hf.le)
  rw [mul_div_cancel₀ _ hf.ne'] at h₃
  have h₄ : gap z (I.inf G.left) < I.card * (M.m * (1 - c/(d-e))) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply (gap_finset_inf_right ..).trans_lt
    exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hn.symm ▸ Nat.ceil_pos.mpr ha))
      (fun _ hi => lt_of_not_ge (hI hi))
  have h₅ := gap_triangle (M.multiplier 0) z (I.inf G.left)
  rw [multiplier, add_zero] at h₅ hz
  rw [G.leftExit, min_eq_left h₂] at h₅
  linarith only [h₃,h₄,h₅,hz]

theorem collect (he : e < d) (hz : gap (M.multiplier 0) z ≤ c) (y : (S.ET C e).Cut) :
    (1 - c/(d-e)) * rk y ≤ gap (z.tensor y) (M.wall C) / M.m := by
  obtain ⟨G⟩ := h.valid.controls
  obtain ⟨r,hr⟩ := G.rightSeparating
  obtain ⟨I,hI,hn⟩ := (h.rich G he hz).exists_subset_card_eq r
  rw [le_div_iff₀' h.valid.pos, ← mul_assoc]
  refine le_trans ?_ (boxes z y (M.wall C) G.left (fun i => (G.right i).tensor ⊤)
    ?_ (M.m * (1 - c/(d-e))) I (fun _ hi => hI hi))
  · rw [cylinder_inf, hr I hn.ge, Sb.bot_tensor, gap, inf_bot_eq, rk_bot, sub_zero]
  · intro i
    rw [wall_eq]
    refine (Mor.push_mono _ (Sb.tensor_mono (G.rectangle i) le_rfl)).trans ?_
    rw [Sb.sup_tensor, Mor.push_sup, Sb.assoc_push_tensor, Sb.assoc_push_tensor,
      Sb.top_tensor_top]

open PeelFiber

variable (x x' : (S.ET C d).Cut)

theorem overlap :
    M.wall C ⊔ M.lift C (x ⊓ x') =
      (M.wall C ⊔ M.lift C x) ⊓ (M.wall C ⊔ M.lift C x') := by
  have hm : Monotone (M.lift C) := (generic R).big_mono M C
  rw [sup_inf_assoc_of_le _ le_sup_left]
  congr 1
  have eq : M.lift C x' = M.lift C ⊤ ⊓ (M.wall C ⊔ M.lift C x') := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ (hm le_top), h.disj, sup_bot_eq]
  rw [show M.lift C (x ⊓ x') = M.lift C x ⊓ M.lift C x' from (generic R).big_inf M C x x']
  conv_lhs => rw [eq, ← inf_assoc, inf_eq_left.mpr (hm le_top)]

theorem cost :
    gap (M.wall C ⊔ M.lift C x) (M.wall C) / M.m = rk x := by
  rw [gap, inf_eq_right.mpr le_sup_left,
    div_eq_iff h.valid.pos.ne', mul_comm, sub_eq_iff_eq_add']
  exact (generic_valid R).len_big_sup C (h.valid.generic_cross h.toFitted) x

theorem error_bound (he : e < d) (hz : gap (M.multiplier 0) z ≤ c)
    (y : (S.ET C e).Cut) :
    (1 - c/(d-e)) * rk y ≤ err M z y x + err M z y x' + rk (x ⊓ x') := by
  apply (h.collect he hz y).trans
  rw [err, err, ← add_div, ← h.cost (x ⊓ x'), ← add_div]
  apply div_le_div_of_nonneg_right _ h.valid.pos.le
  rw [h.overlap]
  exact (gap_triangle ..).trans (add_le_add (gap_inf₂_right ..) le_rfl)

end Frame

/-- Landing on both targets with a rich multiplier. -/
theorem Span.many (h : Span P d e) (he : e < d)
    {z : ℕ → (S.t.T d).Cut} {c : ℝ}
    (hz : ∀ᶠ n in atTop, gap ((P.seam d e n).multiplier 0) (z n) ≤ c)
    {y : (S.ET C e).Cut} {x x' : (S.ET C d).Cut}
    (h₁ : Reaches P z y x) (h₂ : Reaches P z y x') :
    (1 - c/(d-e)) * rk y ≤ rk (x ⊓ x') := by
  have hl := (Tendsto.add h₁ h₂).add_const (rk (x ⊓ x'))
  rw [add_zero, zero_add] at hl
  exact ge_of_tendsto hl (hz.mono fun n hn => (h.frame n).error_bound x x' he hn y)

/-! ### The shifted multiplier -/

theorem World.tail_bound (h : World S) (ha : K.Regular A) (hd : A.mass < d) (r : ℝ) :
    (r - A.moment) * gap (S.l.kernel d A)
      ((S.t.T d).degree.course (S.l.kernel d A) r) ≤ (K.energy A).toReal := by
  have h₁ := (S.t.T d).degree.course_secant (S.l.kernel d A) r A.moment
  have h₂ := h.slope ha hd
  rw [Degree.upside_bot] at h₂
  have h₃ := (S.t.T d).degree.gain_le_capacity r (h.kernel_paid ha hd) le_rfl
  rw [Degree.gain, h.kernel_deg ha hd, EReal.toReal_coe, h.rank_fit hd.le] at h₃
  rw [gap, inf_eq_right.mpr (Degree.course_le ..), h.rank_fit hd.le]
  linarith only [h₁,h₂,h₃]

theorem Stage.energy_sum (h : Stage P) (ha : K.Regular A) (hl : K.Regular L) :
    K.Regular (A + L) ∧
    (K.energy (A+L)).toReal ≤ 2*((K.energy A).toReal + (K.energy L).toReal) := by
  have g := h.energy A L ha hl
  have hn : 2 * (K.energy A + K.energy L) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨ha.2,hl.2⟩)
  refine ⟨⟨ha.1.add hl.1, ne_top_of_le_ne_top hn g⟩, ?_⟩
  simpa [ENNReal.toReal_add ha.2 hl.2] using ENNReal.toReal_mono hn g

theorem Frame.multiplier_le (h : Frame M) (F : Profile K.G) :
    M.multiplier F ≤ M.multiplier 0 :=
  (h.kernel (h.pos.le.trans h.le)).anti (add_le_add le_rfl bot_le)

theorem Frame.multiplier_debit (h : Frame M) (hf : F.mass ≤ d-e) :
    gap (M.multiplier 0) (M.multiplier F) = F.mass := by
  rw [gap, inf_eq_right.mpr (h.multiplier_le F),
    h.valid.rank_multiplier h.toFitted hf,
    h.valid.rank_multiplier h.toFitted (by rw [Profile.mass_zero]; exact sub_nonneg.mpr h.le),
    Profile.mass_zero]
  ring

variable {r s t : ℝ}

def high (M : S.Seam d e) (F : Profile K.G) (r : ℝ) : (S.t.T d).Cut :=
  (S.t.T d).degree.course (M.multiplier F) r

/-- Width-independent bound. -/
def cost (F : Profile K.G) (r : ℝ) : ℝ :=
  F.mass + (2 * (1 + (K.energy F).toReal)) / ((r-F.moment)/2)

namespace Span

variable (h : Span P d e)
include h

theorem free :
    Tendsto (fun n => (K.energy (P.seam d e n).B).toReal + (P.seam d e n).B.moment)
      atTop (𝓝 0) := by
  have hl := h.works.charge.mul h.works.small
  rw [zero_mul] at hl
  exact hl.congr fun n => div_mul_cancel₀ _ (h.works.seam n).pos.ne'

/-- Eventually we miss at most bounded rank of the straight multiplier. -/
theorem codimension (hf : F.mass ≤ d-e) (hF : K.Regular F) (hr : F.moment < r) :
    ∀ᶠ n in atTop, gap ((P.seam d e n).multiplier 0) (high (P.seam d e n) F r) ≤ cost F r := by
  have ha := half_pos (sub_pos.mpr hr)
  filter_upwards [h.free.eventually (ge_mem_nhds (lt_min zero_lt_one ha))] with n hn
  let M := P.seam d e n
  change (K.energy M.B).toReal + M.B.moment ≤ _ at hn
  rw [le_min_iff] at hn
  have hm : (M.B + F).mass < d := by
    rw [Profile.mass_add]
    exact (add_lt_add_of_lt_of_le (h.frame n).broad hf).trans_eq (add_sub_cancel ..)
  obtain ⟨hrg,he⟩ := h.energy_sum (h.frame n).valid.regular hF
  refine (gap_triangle _ (M.multiplier F) _).trans (add_le_add
    ((h.frame n).multiplier_debit hf).le ((le_div_iff₀' ha).mpr ?_))
  have hb : (r - F.moment) / 2 ≤ r - (M.B + F).moment := by
    rw [Profile.moment_add]
    linarith only [hn.2, ENNReal.toReal_nonneg (a := K.energy M.B)]
  refine ((mul_le_mul_of_nonneg_right hb (gap_nonneg ..)).trans
    ((h.tail_bound hrg hm r).trans he)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add ((le_add_of_nonneg_right M.B.moment_nonneg).trans
    hn.1) le_rfl) (by norm_num)

end Span

/-! ### Shift comparison -/

/-- Situation of an exact scalar shift. -/
structure Slide (P : S.Peeler) (A : Profile K.G) (B : S.Ink C)
    (A' : Profile K.G) (B' : S.Ink C) (F : Profile K.G) : Prop where
  src : Active P A B
  tgt : Active P A' B'
  regular : K.Regular F
  carries : ∀ᶠ e in atTop, ∀ d, F.mass ≤ d-e → P.Carries d e F (B' d) (B e)
  mean : (S.occ C A B).moment + C.rank * F.moment ≤ (S.occ C A' B').moment

namespace Slide

variable (h : Slide P A B A' B' F)
include h

theorem pair (he : max A.mass A'.mass < e) (hd : e < d) (hf : F.mass ≤ d-e)
    (hc : P.Carries d e F (B' d) (B e)) (hr : F.moment < r) (ht : r+s < t+F.moment) :
    (1 - cost F r/(d-e)) * count B e s ≤ rk (level B d t ⊓ level B' d (t + F.moment)) := by
  rw [max_lt_iff] at he
  have hs := h.src.broad_span he.1 hd.le
  let z n := high (P.seam d e n) F r
  have hz (n) : z n ≤ (P.seam d e n).multiplier F := Degree.course_le ..
  refine hs.many hd (hs.codimension hf h.regular hr)
    (hs.mono (h.src.straight he.1 hd.le (by linarith only [ht,hr]))
      (fun n => (hz n).trans ((hs.frame n).multiplier_le F)) le_rfl le_rfl) ?_
  rw [level_eq, level_eq]
  have hp (n) : (S.t.T d).degree.Paid (z n) := Degree.course_paid _ _ _
  refine hs.transport h.src.coef ht (h.tgt.paid (he.2.trans hd)).paid hp ?_
    (hs.mono ((carries_iff ..).mp hc) hz le_rfl le_rfl)
  refine tendsto_const_nhds.congr fun n => ?_
  rw [show (S.t.T d).degree.downside ⊥ (z n) r = 0 from le_antisymm
    (Degree.course_downside ..) (Degree.downside_nonneg _ _ (hp n) bot_le), zero_div]

theorem widen {f : ℝ} (hf : F.mass < f) (hr : F.moment < r) (ht : r+s < t+F.moment) :
    (1 - cost F r/f) * S.kappa C B s ≤ rate (S.rise C B t ⊔ S.rise C B' (t+F.moment)) := by
  let ρ := rate (S.rise C B t ⊔ S.rise C B' (t+F.moment))
  have hl : Tendsto (fun e => (1+f/e)*ρ) atTop (𝓝 ρ) := by
    have k : Tendsto (fun e => f/e) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (k.const_add 1).mul_const ρ
  apply le_of_tendsto_of_tendsto ((h.src.germ.tendsto_rank s).const_mul _) hl
  filter_upwards [eventually_gt_atTop (max A.mass A'.mass), h.carries] with e he hc
  have he' : 0 < e := lt_of_le_of_lt (le_max_of_le_left A.mass_nonneg) he
  have hd : e < e+f := lt_add_of_pos_right _ (F.mass_nonneg.trans_lt hf)
  have hs := ((h.src.steady t).sup (h.tgt.steady (t+F.moment))).rank_le (he.trans hd)
  have hfd : F.mass ≤ e+f-e := by rw [add_sub_cancel_left]; exact hf.le
  have k := h.pair he hd hfd (hc _ hfd) hr ht
  rw [add_sub_cancel_left] at k
  rw [← mul_div_assoc, div_le_iff₀' he', ← mul_assoc, mul_add e,
    mul_div_cancel₀ _ he'.ne', mul_one]
  exact k.trans hs

/-- Full primal rank on the overlap. First let the excess width f
go to infinity (after the base width did); then s ↑ t. -/
theorem full (t : ℝ) :
    rate (S.rise C B t ⊔ S.rise C B' (t+F.moment)) = S.kappa C B t := by
  have hs := h.src.steady t
  refine le_antisymm (hs.rate_anti (hs.sup (h.tgt.steady _)) le_sup_left)
    (le_of_tendsto (h.src.front.left t) ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
  obtain ⟨r,hr,ht⟩ := exists_between (show F.moment < t + F.moment - s by linarith)
  have k : Tendsto (fun f => cost F r/f) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have l := (k.const_sub 1).mul_const (S.kappa C B s)
  rw [sub_zero, one_mul] at l
  apply le_of_tendsto l
  filter_upwards [eventually_gt_atTop F.mass] with f hf
  exact h.widen hf hr (lt_sub_iff_add_lt.mp ht)

theorem shift (t : ℝ) :
    S.kappa C B' (t + F.moment) = S.kappa C B t ∧
    fluence (S.kappa C B') (t + F.moment) = fluence (S.kappa C B) t := by
  refine h.src.front.shift h.tgt.front ?_ h.mean t
  intro u
  rw [← h.full u]
  have hs := h.tgt.steady (u + F.moment)
  exact hs.rate_anti ((h.src.steady u).sup hs) le_sup_right

theorem rate_inf (t : ℝ) :
    rate (S.rise C B t ⊓ S.rise C B' (t+F.moment)) = S.kappa C B t := by
  have k := (h.src.steady t).rate_mod (h.tgt.steady (t+F.moment))
  rwa [h.full t, rate_rise, rate_rise, (h.shift t).1, add_left_inj] at k

end Slide

/-! ### Adjunction of a second slot -/

variable {w : ℝ} {Y : S.Ink C}

theorem moment_le (h : A.toFun ≤ᵐ[K.κ] L.toFun) : A.moment ≤ L.moment := by
  rw [Profile.moment_eq_mass_weight, Profile.moment_eq_mass_weight]
  apply mass_le
  filter_upwards [h] with z hz
  rw [Profile.weight_apply, Profile.weight_apply]
  exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le

theorem moment_eq (h : A.toFun =ᵐ[K.κ] L.toFun) : A.moment = L.moment :=
  (moment_le h.le).antisymm (moment_le h.ge)

theorem sum_left (A L : Profile K.G) : A.toFun ≤ᵐ[K.κ] (A+L).toFun :=
  .of_forall (fun z => le_add_of_nonneg_right (L.nonneg z))

theorem sum_right (A L : Profile K.G) : L.toFun ≤ᵐ[K.κ] (A+L).toFun :=
  .of_forall (fun z => le_add_of_nonneg_left (A.nonneg z))

theorem pair_width (hw : (A+L).mass < w) : A.mass < w ∧ L.mass < w :=
  ⟨(mass_le (sum_left A L)).trans_lt hw, (mass_le (sum_right A L)).trans_lt hw⟩

/-- Occupation moment. -/
abbrev flash (A : Profile K.G) (B : S.Ink C) : ℝ := (S.occ C A B).moment

namespace World

variable (h : World S)
include h

theorem disjoint (hl : Payload K A L) (hw : (A+L).mass ≤ w) (C : R.Bundle) :
    Disjoint (S.slot C w A) (S.slot C w L) :=
  h.slot_disjoint ((mass_both (sum_left A L) (sum_right A L)).trans hw) hl.off

theorem flash_mod (hb : S.Read C A B) (hy : S.Read C A Y) :
    flash A (B ⊔ Y) + flash A (B ⊓ Y) = flash A B + flash A Y := by
  unfold flash
  rw [← Profile.moment_add, ← Profile.moment_add]
  exact moment_eq (h.occ_mod hb hy)

theorem flash_mono (hb : S.Read C A B) (hy : S.Read C A Y)
    (hw : A.mass < w) (hk : B w ≤ Y w) :
    flash A B ≤ flash A Y :=
  moment_le (h.occ_mono hb hy hw hk)

theorem flash_zero (hb : S.Read C A B) (hw : A.mass < w) (hk : B w = ⊥) :
    flash A B = 0 := by
  unfold flash
  rw [← Profile.moment_zero (G := K.G)]
  exact moment_eq ((h.occ_congr hb (S.read_bot ..) hw hk).trans (h.occ_bot C A))

omit h [Compatible R] in
theorem flash_uniform {r : ℝ} (hr : 0 ≤ r)
    (hk : ∀ᵐ z ∂K.κ, S.occ C A B z = r * A z) :
    flash A B = r * A.moment := by
  refine Eq.trans ?_ (Profile.moment_smul A ⟨r,hr⟩)
  exact moment_eq hk

theorem flash_fill (C : R.Bundle) (A : Profile K.G) :
    flash A (S.fill C A) = C.rank * A.moment :=
  flash_uniform (R.rank_nonneg _) (h.occ_fill C A)

theorem flash_union (hl : Payload K A L) (hb : S.Read C A B) (hy : S.Read C L Y) :
    flash (A+L) (B ⊔ Y) = flash A B + flash L Y := by
  have hb' := h.read_widen (sum_left A L) hb
  have hy' := h.read_widen (sum_right A L) hy
  obtain ⟨w,hw⟩ := exists_gt (A+L).mass
  have hi := (h.disjoint hl hw.le C).mono (hb.le_slot (pair_width hw).1)
    (hy.le_slot (pair_width hw).2)
  have hm := h.flash_mod hb' hy'
  rw [h.flash_zero (h.read_inf hb' hy') hw hi.eq_bot, add_zero] at hm
  rw [hm]
  unfold flash
  rw [moment_eq (h.occ_widen (sum_left A L) hb), moment_eq (h.occ_widen (sum_right A L) hy)]

end World

theorem Active.adjoin (h : Active P A B) (k : Active P L Y) :
    Active P (A+L) (B ⊔ Y) where
  peeler := h.peeler
  energy := h.energy
  toLive := by
    obtain ⟨w,hw⟩ := exists_gt (A+L).mass
    exact h.live h.coef (h.energy_sum h.regular k.regular).1
      ((h.read_widen (sum_left A L) h.read).sup (h.read_widen (sum_right A L) k.read))
      hw ((h.paid (pair_width hw).1).sup (k.paid (pair_width hw).2))
  carries he hd :=
    (h.broad_span (pair_width he).1 hd).test.rules.sup
      (h.carries (pair_width he).1 hd) (k.carries (pair_width he).2 hd)

theorem Stage.fill (h : Stage P) (hc : C.Neutral) (ha : K.Regular A) :
    Active P A (S.fill C A) where
  peeler := h.peeler
  energy := h.energy
  toLive := by
    obtain ⟨w,hw⟩ := exists_gt A.mass
    exact h.live hc ha (h.read_fill ..) hw (h.slot_paid hc ha hw)
  carries he hd := by
    have g := h.span (A.mass_nonneg.trans_lt he) hd
    have k := g.test.rules.slot 0 A C (by rw [Profile.mass_zero]; exact sub_nonneg.mpr hd)
      he ha.1
    rw [zero_add] at k
    exact k

abbrev plus (B : S.Ink C) (L : Profile K.G) := B ⊔ S.fill C L

theorem Active.flash_plus (h : Active P A B) (hl : Payload K A L) :
    flash (A+L) (plus B L) = flash A B + C.rank * L.moment := by
  rw [plus, h.flash_union hl h.read (h.read_fill ..), h.flash_fill]

theorem Active.slide (h : Active P A B) (hl : Payload K A L) :
    Slide P A B (A+L) (plus B L) L where
  src := h
  tgt := h.adjoin (h.fill h.coef hl.regular)
  regular := hl.regular
  mean := (h.flash_plus hl).ge
  carries := by
    filter_upwards [eventually_gt_atTop A.mass] with e he d hd
    have he' := sub_nonneg.mp (L.mass_nonneg.trans hd)
    have g := h.broad_span he he'
    have k := g.test.rules.slot L 0 C hd (by rw [Profile.mass_zero]; exact g.pos)
      Profile.Jordan.zero
    rw [add_zero, h.slot_bot C g.pos.le] at k
    have m := g.test.rules.sup (g.test.rules.of_zero (h.carries he he') L) k
    rw [sup_bot_eq] at m
    exact m

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure
