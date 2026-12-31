module

public import OAI.NumberTheory.Langlands.Fr.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Normalization
public import OAI.NumberTheory.Langlands.Witt.Untilt
import OAI.NumberTheory.Langlands.Fr.RibbonBasic
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltClosed
import OAI.NumberTheory.Langlands.NormCp
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Tag evaluation on a facet

A `Lens` is a cell with a tag. It reads out the pickup coordinates
of integral columns on the larger lattice modulo that tag.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open _root_.OAI.NumberTheory.Langlands.Witt Fr Digit Real Matrix

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "V" => ι → FrameC p
local notation "Mod" => Submodule (AinfC p) (ι → FrameC p)
local notation "inc" => algebraMap A R

@[ext] structure Lens (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] where
  tag : Tag p (Tilt p (Cp p))
  frame : Fr p ι
  pick : Finset ι

namespace Lens

open ArithmeticGeometry.Langlands

variable (s : Lens p ι)

def cell : Cell p ι := ⟨s.frame, s.pick, s.tag.z⟩

abbrev L := Untilt s.tag.primitive

def θ : A →+* s.L :=
  (unitBall s.L).subtype.comp (Untilt.eval s.tag.primitive)

/-- Pickup reduction. -/
def Sees (v : V) (u : s.pick → s.L) :=
  ∃ x : ι → A, (s.frame⁻¹).val *ᵥ v = (fun i => inc (x i)) ∧
    ∀ i : s.pick, s.θ (x i) = u i

lemma deep : ∃ d > 0, s.cell.factor.val - p ∈ Fr.ideal p d := by
  obtain ⟨d, hd, h⟩ := s.tag.deep
  rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, map_natCast] at h
  exact ⟨d, hd, h⟩

lemma fit : s.cell.Fit := by
  refine ⟨⟨s.tag.α, rfl⟩, ?_⟩
  obtain ⟨d, hd, h⟩ := s.deep
  have hr := Frame.red_eq_zero (div_pos hd (logP_pos p)) h
  rw [map_sub, sub_eq_zero] at hr
  exact (show ord s.cell.factor.val = ord (p:R) by rw [ord, ord, hr]).trans ord_p

private lemma rad_exp (x : ℝ) : pRad p x = exp (-(x * logP p)) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  rw [pRad, rpow_def_of_pos hp, logP, mul_neg, mul_comm x]

lemma bracket {q : ℚ} (hq : 0 ≤ q) :
    ‖s.θ (boxBracket p q)‖ = exp (-(q * logP p)) := by
  rw [boxBracket_eq]
  change ‖Untilt.eval s.tag.primitive (WittVector.teichmuller p _)‖ = _
  rw [Untilt.norm_eval_teichmuller]
  change ‖(boxTilt p q).val‖ = _
  rw [boxTilt_val _ hq, Tilt.norm_scale, rad_exp]

lemma lifts {z : s.L} (h : ‖z‖ ≤ 1) : ∃ y, s.θ y = z := by
  obtain ⟨y, hy⟩ := Untilt.eval_surjective s.tag.primitive ⟨z, h⟩
  exact ⟨y, congrArg Subtype.val hy⟩

lemma cost_nonneg {d : ℝ} {q : ℚ} (hd : 0 ≤ d) (hq : d ≤ q * logP p) : 0 ≤ q :=
  by exact_mod_cast nonneg_of_mul_nonneg_left (hd.trans hq) (logP_pos p)

lemma lifts_deep {z : s.L} {d : ℝ} (hd : 0 ≤ d) (h : ‖z‖ ≤ exp (-d)) :
    ∃ q : ℚ, d ≤ q * logP p ∧ ∃ y : A, s.θ (boxBracket p q * y) = z := by
  by_cases hz : z = 0
  · obtain ⟨q, hq⟩ := exists_rat_gt (d / logP p)
    exact ⟨q, (div_le_iff₀ (logP_pos p)).mp hq.le, 0, by simp [hz]⟩
  have h1 := h.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hd))
  obtain ⟨x, hx⟩ := Untilt.exists_eval_teichmuller s.tag.primitive ⟨z, h1⟩
  have he : ‖x.val‖ = ‖z‖ := by
    change ‖x‖ = _
    rw [← Untilt.norm_eval_teichmuller s.tag.primitive, hx]; rfl
  obtain ⟨q, hq⟩ := Tilt.exists_depth_rat (x:=x.val)
    (norm_ne_zero_iff.mp (by rw [he]; exact norm_ne_zero_iff.mpr hz))
  rw [he, rad_exp] at hq
  have qd : d ≤ q * logP p := neg_le_neg_iff.mp (exp_le_exp.mp (hq ▸ h))
  have hb := s.bracket (cost_nonneg hd qd)
  have bn := norm_pos_iff.mp (hb.symm ▸ exp_pos _ : 0 < ‖s.θ (boxBracket p q)‖)
  obtain ⟨y, hy⟩ := s.lifts (z := z / s.θ (boxBracket p q)) (by
    rw [norm_div, hq, hb, div_self (exp_pos _).ne'])
  exact ⟨q, qd, y, by rw [map_mul, hy, mul_div_cancel₀ z bn]⟩

namespace Sees

variable {s} {v w : ι → FrameC p} {u r : s.pick → s.L}

lemma mem (h : s.Sees v u) : v ∈ deck s.frame := by
  obtain ⟨x, hx, _⟩ := h
  rw [mem_deck, hx]
  exact fun i => ⟨x i, rfl⟩

lemma exists_of_mem (h : v ∈ deck s.frame) : ∃ u, s.Sees v u := by
  choose x hx using mem_deck.mp h
  exact ⟨fun i => s.θ (x i), x, funext (fun i => (hx i).symm), fun _ => rfl⟩

lemma unique (h : s.Sees v u) (k : s.Sees v r) : u = r := by
  obtain ⟨x, hx, a⟩ := h
  obtain ⟨y, hy, b⟩ := k
  funext i
  rw [← a, ← b, Frame.algebraMap_injective (congrFun (hx.symm.trans hy) i)]

lemma sub (h : s.Sees v u) (k : s.Sees w r) : s.Sees (v - w) (u - r) := by
  obtain ⟨x, hx, a⟩ := h
  obtain ⟨y, hy, b⟩ := k
  exact ⟨x - y, by rw [mulVec_sub, hx, hy]; ext; simp, fun i => by simp [a, b]⟩

lemma smul (h : s.Sees v u) (y : A) : s.Sees (y • v) (s.θ y • u) := by
  obtain ⟨x, hx, a⟩ := h
  exact ⟨y • x, by rw [mulVec_smul, hx]; funext i; simp [Algebra.smul_def],
    fun i => by simp [a]⟩

lemma sum {J : Type} [Fintype J] {f : J → (V)} {g : J → s.pick → s.L}
    (h : ∀ j, s.Sees (f j) (g j)) : s.Sees (∑ j, f j) (∑ j, g j) := by
  choose x hx a using h
  exact ⟨∑ j, x j, by rw [mulVec_sum]; funext i; simp only [Finset.sum_apply, hx, map_sum],
    fun i => by simp [a]⟩

lemma lower (h : s.Sees v 0) : v ∈ deck s.cell.lower := by
  obtain ⟨x, hx, a⟩ := h
  let k : ι → Rˣ := fun i => if i ∈ s.pick then s.tag.z else 1
  change v ∈ deck (s.frame * Cell.diagFr k)
  rw [mem_deck, _root_.mul_inv_rev, ← map_inv, Units.val_mul, ← mulVec_mulVec, hx]
  intro i
  change ((diagonal fun j => ((k j)⁻¹).val) *ᵥ (fun i => inc (x i))) i ∈ _
  rw [mulVec_diagonal]
  by_cases hi : i ∈ s.pick
  · have h0 : Untilt.eval s.tag.primitive (x i) = 0 := Subtype.ext (a ⟨i, hi⟩)
    obtain ⟨y, hy⟩ := (Untilt.eval_eq_zero _ _).mp h0
    refine ⟨y, Eq.symm ((Units.inv_mul_eq_iff_eq_mul _).mpr ?_)⟩
    simp [hy, k, hi]
  · exact ⟨x i, by simp [k, hi]⟩

open scoped Pointwise

lemma lower_lag (h : s.Sees v 0) {d : ℝ} (hd : 0 ≤ d)
    (hv : v ∈ lag d (deck s.frame)) :
    v ∈ lag d (deck s.cell.lower) := by
  let I := {q : ℚ // d ≤ q * logP p}
  let M (q : I) := boxBracket p q • deck s.frame
  have hm : Antitone M := by
    intro q r le
    simp only [M, ← lag_q]
    exact lag_anti (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr le) (logP_pos p).le)
  have : Nonempty I := by
    obtain ⟨q, hq⟩ := exists_rat_gt (d / logP p)
    exact ⟨⟨q, (div_le_iff₀ (logP_pos p)).mp hq.le⟩⟩
  have le : lag d (deck s.frame) ≤ iSup M :=
    lag_le.mpr fun q hq => le_iSup M ⟨q, hq⟩
  obtain ⟨q, hq⟩ := (Submodule.mem_iSup_of_directed M hm.directed_le).mp (le hv)
  obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hq
  refine bracket_le_lag q.prop ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨w, ?_, rfl⟩)
  obtain ⟨u, hu⟩ := exists_of_mem hw
  have he := (hu.smul _).unique h
  have hb : s.θ (boxBracket p q) ≠ 0 :=
    norm_pos_iff.mp (by rw [s.bracket (cost_nonneg hd q.prop)]; exact exp_pos _)
  cases (smul_eq_zero.mp he).resolve_left hb
  exact hu.lower

end Sees

end Lens

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
