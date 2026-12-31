module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid.LensProjection
public import OAI.NumberTheory.Langlands.LProfile.Shave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.AimRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.SatTensor

/-! Local exact invariance under null profile addition via a focusing auxiliary. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Ambient R]

open Ctx Arith
open scoped Analysis.Langlands.Frobenius

/-- Assumptions for volume geometry. -/
structure Model [T2Space G] [SecondCountableTopology G]
    (t : VTape R G) (p : TimeMode G) (W : LProfile G → Prop) (a : ℝ) :
    Prop extends Valid t, Wave t p W a where
  canFocus : t.k.CanFocus
  regular : t.k.RegularLaws
  slopes : t.k.FocusSlopeLaws

variable [T2Space G] [SecondCountableTopology G]

lemma model [KernelAPI] [FocusSlopeAPI] {t : VTape R G} {p : TimeMode G}
    {W : LProfile G → Prop} {a m : ℝ} (ht : t.k.Good t.s m) (hw : Wave t p W a) :
    Model t p W a :=
  ⟨valid ht, hw, ht.canFocus, ht.regular, ht.focusSlope⟩

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

open _root_.MeasureTheory

lemma bead {n ε : ℝ} (hn : 0 < n) {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 (1 : TimeGroup G))
    {c : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ u : ℝ, ∃ M : LProfile G, 0 < M.mass ∧ u - M.mass = n ∧ M.Tiny U c ∧
      ∃ q : (t.k.T u).Rational (t.kernel u M),
        (∫ s, |s - n| ∂q.quotBundle.slope) ≤ q.quotBundle.rank * ε := by
  let l := t.k.focusing n 1
  have : l.NeBot := KernelSource.CanFocus.neBot h.canFocus hn 1
  let u (f : Profile G) := n + f.mass
  have ha := t.k.aims_focusing n 1
  have hu : Tendsto u l (𝓝 n) := by simpa [u] using ha.mass.const_add n
  have hb : t.k.Aims l u 1 id :=
    ha.change_width h.regular hn (.of_forall fun _ => le_rfl)
      (hu.eventually (ge_mem_nhds (show n < n+1 by linarith)))
  have hd := h.slopes.concentration h.ranks hb hn hu
  rw [scale_one, mul_one] at hd
  obtain ⟨f,hf,hf',he'⟩ := ((hb U hU c hc).and ((hb.rational h.ranks hn hu).and
    (hd.eventually (gt_mem_nhds (mul_pos h.mult_pos he))))).exists
  have hu' : 0 ≤ u f := add_nonneg hn.le hf.mass_pos.le
  simp only [id_eq] at hf hf' he'
  refine ⟨_, LProfile.ofProfile f hf.lsc, hf.mass_pos, add_sub_cancel_right n f.mass,
    fun x hx => ⟨hf.support hx.ne', hf.le x⟩, ?_⟩
  rw [t.kernel_ofProfile h.ranks hu']
  refine ⟨hf', ?_⟩
  have e : ∀ D : R.Bundle, (∫ s, |s-n| ∂D.slope) = D.dAbs n := fun D => by
    rw [slope_dev, Bundle.dAbs, Bundle.dNeg, Bundle.dPlus_eq_profit]
    ring
  rw [e, ← KernelSource.residue_eq hf',
    h.ranks.rank_residue (show f.mass ≤ u f from le_add_of_nonneg_left hn.le) hf',
    mul_right_comm]
  exact ((div_lt_iff₀ hf.mass_pos).mp he').le

omit h [Ambient R] in
private lemma tensor_match {A B C : R.Bundle} {U : A.Cut} {V : B.Cut} {Z : C.Cut} {n : ℝ}
    (hx : Matched A B U V n) (hz : C.Rational Z) :
    Matched (C.tensor A) (C.tensor B) (Z.tensor U) (Z.tensor V) n := by
  obtain ⟨hr,d,hU,hV⟩ := hx
  have hu : A.Rational U := Bundle.d_ne_bot.mp (by rw [hU]; exact EReal.coe_ne_bot _)
  have hv : B.Rational V := Bundle.d_ne_bot.mp (by rw [hV]; exact EReal.coe_ne_bot _)
  refine ⟨by rw [Sb.rk_tensor, Sb.rk_tensor, hr],
    hz.subbundle.deg * rk U + d * rk Z, ?_, ?_⟩
  · rw [Bundle.d_tensor hz hu, hz.d_eq_subbundle, hU, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    rfl
  · rw [Bundle.d_tensor hz hv, hz.d_eq_subbundle, hV, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, hr, Sb.rk_tensor, show R.rank V.obj = rk V from rfl,
      show R.rank Z.obj = rk Z from rfl]
    ring_nf

variable {x : Ctx R.Bundle} {A B : x.space.Cut}
variable {F P : LProfile G} {w w' : ℝ}

lemma rational_kernel (hf : W F) (hw : F.mass < w) : (t.k.T w).Rational (t.kernel w F) :=
  Bundle.d_ne_bot.mp (by rw [h.d_kernel hf hw]; exact EReal.coe_ne_bot _)

lemma rational_lens (ha : t.s.Core x.space A) (hb : x.space.Rational B)
    (hf : W F) (hw : F.mass < w) :
    (x.pair (t.leaf w)).space.Rational (t.lens A B w F) := by
  have hu : (x.space.tensor (t.k.T w)).Rational (t.γ x w A) := by
    apply Bundle.d_ne_bot.mp
    have : (x.space.tensor (t.k.T w)).d (t.γ x w A) = 0 :=
      h.sect.clear_sections (F.mass_nonneg.trans hw.le) ha
    simp [this]
  exact hu.inf (hb.tensor (h.rational_kernel hf hw))

lemma matched_kernel (hf : W F) (hw : F.mass < w) (he : w' - P.mass = w)
    (hp : W P) (hq : P.coord p = 0) :
    Matched (t.k.T w) (t.k.T w') (t.kernel w F) (t.kernel w' (F+P)) P.moment := by
  have hw' : (F+P).mass < w' := by rw [LProfile.mass_add]; linarith
  unfold Matched
  rw [h.toValid.rk_kernel (F.mass_nonneg.trans hw.le),
    h.toValid.rk_kernel ((F+P).mass_nonneg.trans hw'.le),
    h.d_kernel hf hw, h.d_kernel (h.add hf hp) hw',
    LProfile.moment_add, LProfile.coord_add, hq, add_zero,
    show w' - (F+P).mass = w - F.mass by rw [LProfile.mass_add, ← he]; ring,
    max_eq_left (sub_nonneg.mpr hw.le)]
  exact ⟨rfl, _, rfl, by ring_nf⟩

open scoped RankMetric in
lemma tendsto_lens (hw : 0 ≤ w) :
    Tendsto (fun j => t.lens A B w (F + P.shave j)) atTop
      (𝓝 (t.lens A B w (F+P))) := by
  have ht : Tendsto (fun j => t.kernel w (F + P.shave j)) atTop
      (𝓝 (t.kernel w (F+P))) :=
    t.tendsto_kernel h.ranks hw _
      (by simpa only [LProfile.mass_add] using tendsto_const_nhds.add P.tendsto_mass_shave)
      (.of_forall fun j => Or.inl (add_le_add le_rfl (P.shave_le j)))
  simp_rw [lens, Sb.tensor_eq_inf]
  exact tendsto_const_nhds.inf_nhds (tendsto_const_nhds.inf_nhds (Sb.tendsto_tLeft ht))

lemma lens_shave (hw : 0 ≤ w) (j : ℕ) :
    t.lens A B w (F+P) ≤ t.lens A B w (F + P.shave j) :=
  inf_le_inf le_rfl (Sb.tensor_mono le_rfl (h.kernel_anti hw
    (add_le_add le_rfl (P.shave_le j))))

omit h [T2Space G] [SecondCountableTopology G] in
private lemma moment_pos (P : LProfile G) (hp : P ≠ 0) : 0 < P.moment := by
  have hsupp : Function.support (fun x => Real.exp x.1.toAdd * P x) = {x | 0 < P x} := by
    ext x
    rw [Function.mem_support, Set.mem_ofPred_eq, mul_ne_zero_iff]
    exact ⟨fun h => (P.nonneg x).lt_of_ne h.2.symm, fun h => ⟨Real.exp_ne_zero _, h.ne'⟩⟩
  rw [LProfile.moment, integral_pos_iff_support_of_nonneg
      (fun x => mul_nonneg (Real.exp_pos _).le (P.nonneg x)) P.integrable_weight, hsupp]
  apply IsOpen.measure_pos (μ := kappa G) (P.lower.isOpen_preimage _)
  by_contra hc
  exact hp (by ext; exact le_antisymm (not_lt.mp (fun hx => hc ⟨_,hx⟩)) (P.nonneg _))

variable [ChargeTensorAPI]

/-- Edge-addition comparison. The forward inequality does not
require purity of the original edge. -/
lemma lens_add_null (hx : x.Neutral) (ha : t.s.Core x.space A) (hb : t.s.Core x.space B)
    (hp : W P) (hq : P.coord p = 0)
    (hw : F.mass < w) (he : w' - P.mass = w) {v : ℝ} (hv : 0 ≤ v) :
    let H := (x.pair (t.leaf w)).space.degree.capacity (t.lens A B w F) v
    let H' := (x.pair (t.leaf w')).space.degree.capacity
      (t.lens A B w' (F+P)) (v + P.moment)
    H ≤ H' ∧ (W F → x.space.Rational B → H = H') := by
  dsimp only
  by_cases hn : P = 0
  · subst P
    simp only [LProfile.mass_zero, sub_zero] at he
    subst w'
    simp
  have hn' := moment_pos P hn
  have hw₀ := F.mass_nonneg.trans hw.le
  have hw' : 0 ≤ w' := by linarith [P.mass_nonneg]
  have hwit (j : ℕ) (ε : ℝ) (he' : 0 < ε) :
      Witness (x.pair (t.leaf w)).space (x.pair (t.leaf w')).space
        (t.lens A B w F) (t.lens ⊤ B w F)
        (t.lens A B w' (F + P.shave j)) (t.lens ⊤ B w' (F + P.shave j))
        P.moment ε := by
    obtain ⟨U,hU,c,hc,hr⟩ := P.rect_shave j (h.continuous hp)
    obtain ⟨u,M,hM,heM,hmt,hm,hmc⟩ := h.bead hn' hU hc he'
    have hu : 0 ≤ u := by linarith
    apply h.witness_joinEdge hx hu hw₀ hw' he _ ha hb (hr _ hmt) heM hM hm hmc
    have hm' : P.rev.mass < u := by rw [LProfile.mass_rev]; linarith
    rw [h.d_kernel (h.rev hp) hm', LProfile.moment_rev, LProfile.coord_rev, hq, star_zero, norm_zero,
      h.toValid.rk_kernel hu, max_eq_left (sub_nonneg.mpr hm'.le)]
    ring_nf
  obtain ⟨hf,hr⟩ := transport (h.tendsto_lens hw') (h.tendsto_lens hw')
    (h.lens_shave hw') (h.lens_shave hw') hwit hv
  refine ⟨hf, fun hF hB => hf.antisymm (hr (h.rational_lens ha hB hF hw) ?_ ?_)⟩
  · have hlt := (sub_pos.mpr hw).le
    rw [h.rk_lens ha hb hw₀ F hlt rfl,
      h.rk_lens ha hb hw' (F+P) hlt (by rw [LProfile.mass_add, ← he]; ring)]
  · rw [h.lens_base hx hw₀, h.lens_base hx hw']
    exact tensor_match (h.matched_kernel hF hw he hp hq) hB

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
