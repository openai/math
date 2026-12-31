module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Split
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rank

/-!
# Numerical laws of a split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

variable {R : Type} {F : W.Frame d} {ρ σ τ : R → d.R} {b : R}

private theorem put_zero (h : F.Sound) (u) : F.put u 0 = 0 :=
  add_right_injective _ (show F.put u 0 + F.put u 0 = F.put u 0 + 0 by
    rw [← h.add, add_zero, add_zero])

theorem Splits.zero (h : F.Splits ρ b σ τ) (hF : F.Sound) {x} (hx : ρ x = 0) :
    σ x = 0 ∧ τ x = 0 := by
  obtain ⟨B, _, _, _, _, _, e⟩ := h.joint ∅
  obtain ⟨g, eg, es, et⟩ := e x (by rw [hx]; exact (d.onWord _).zero_mem)
  have hg : g = 0 := hF.inj B.u (by rw [← eg, hx, put_zero hF])
  rw [es, et, hg, Corner.read_zero, Corner.read_zero, put_zero hF, put_zero hF]
  exact ⟨rfl,rfl⟩

theorem Splits.ker (h : F.Splits ρ b σ τ) (hF : F.Sound) : σ b = 0 := by
  obtain ⟨t, ht⟩ := d.cover (ρ b)
  obtain ⟨B, f, _, ef, hf, _, e⟩ := h.joint t
  obtain ⟨g, eg, es, _⟩ := e b ht
  have : g = f := hF.inj _ (eg.symm.trans ef)
  rw [es, this, show B.ker.read f = 0 from hf.ker_zero, put_zero hF]

theorem Splits.quot (h : F.Splits ρ b σ τ) (hF : F.Sound) {x} (hx : ρ b * ρ x = 0) :
    τ x = 0 := by
  obtain ⟨t, ht⟩ := d.cover (ρ x)
  obtain ⟨B, f, _, ef, hf, _, e⟩ := h.joint t
  obtain ⟨g, eg, _, et⟩ := e x ht
  have hg : g ≫ₐ f = 0 :=
    hF.inj B.u (by rw [hF.seq, ← eg, ← ef, hx, put_zero hF])
  rw [et, show B.quot.read g = 0 from hf.quot_zero hg, put_zero hF]

variable {s : Scores A d.R} [W.Laws]

theorem Splits.rat (h : F.Splits ρ b σ τ) (hF : F.Good s) {x} (hx : s.rat (ρ x)) :
    s.rat (σ x) ∧ s.rat (τ x) := by
  obtain ⟨t, ht⟩ := d.cover (ρ x)
  obtain ⟨B, _, _, _, _, hv, e⟩ := h.joint t
  obtain ⟨g, eg, es, et⟩ := e x ht
  rw [es, et, (hF.pres _).rat_iff, (hF.pres _).rat_iff]
  rw [eg, (hF.pres _).rat_iff] at hx
  exact ⟨W.seq.rat hv.ker.i.rat (W.seq.rat hx hv.ker.p.rat),
    W.seq.rat hv.quot.i.rat (W.seq.rat hx hv.quot.p.rat)⟩

/-- Normalize any weighted sum comparison across the two grades. -/
theorem Block.mix (B : Block P) (hF : F.Good s)
    {f} (hf : B.fork.IsKernel f) (a b : ℝ) :
    (1 - s.rank (F.put B.u f)) * (a * (W.size B.v.obj)⁻¹) +
      s.rank (F.put B.u f) * (b * (W.size B.w.obj)⁻¹) =
        (a + b) * (W.size B.u.obj)⁻¹ := by
  have nz (u : P.Word) := (inv_pos.mp (hF.pres u).pos).ne'
  have hv :
      1 - W.size B.w.obj * (W.size B.u.obj)⁻¹ =
      W.size B.v.obj * (W.size B.u.obj)⁻¹ := by
    rw [sub_eq_iff_eq_add, ← add_mul,
      show W.size B.v.obj + W.size B.w.obj = _ from B.fork.size, mul_inv_cancel₀ (nz _)]
  rw [(hF.pres _).rank, show W.score.rank f = W.size B.w.obj from hf.rank, hv, add_mul]
  have cancel (u : P.Word) (x) :
      W.size u.obj * (W.size B.u.obj)⁻¹ * (x * (W.size u.obj)⁻¹) =
        x * (W.size B.u.obj)⁻¹ := calc
    _ = (W.size u.obj * (W.size u.obj)⁻¹) * (x * (W.size B.u.obj)⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (nz _), one_mul]
  rw [cancel, cancel]

theorem Splits.rank_le (h : F.Splits ρ b σ τ) (hF : F.Good s) (split : W.KerSplit)
    {x} (hx : s.rat (ρ x)) (hc : Commute (ρ b) (ρ x)) :
    (1 - s.rank (ρ b)) * s.rank (σ x) + s.rank (ρ b) * s.rank (τ x) ≤ s.rank (ρ x) := by
  obtain ⟨t, ht⟩ := d.cover (ρ x)
  obtain ⟨B, f, _, ef, hf, hv, e⟩ := h.joint t
  obtain ⟨g, eg, es, et⟩ := e x ht
  have hg : g ≫ₐ f = f ≫ₐ g := hF.inj B.u (by rw [hF.seq, hF.seq, ← eg, ← ef]; exact hc)
  rw [eg, (hF.pres _).rat_iff] at hx
  have hle := B.fork.rank_le split (hf.isSub hg)
    (W.seq.rat hv.ker.i.rat (W.seq.rat hx hv.ker.p.rat))
  rw [ef, es, et, eg, (hF.pres B.v).rank, (hF.pres B.w).rank,
    B.mix hF hf, (hF.pres B.u).rank]
  exact mul_le_mul_of_nonneg_right hle (hF.pres B.u).pos.le

theorem Splits.full (h : F.Splits ρ b σ τ) (hF : F.Good s)
    {x} (hc : Commute (ρ b) (ρ x)) (hx : s.rank (ρ x) = 1) :
    s.rank (σ x) = 1 ∧ s.rank (τ x) = 1 := by
  obtain ⟨t, ht⟩ := d.cover (ρ x)
  obtain ⟨B, f, _, ef, hf, _, e⟩ := h.joint t
  obtain ⟨g, eg, es, et⟩ := e x ht
  have hg : g ≫ₐ f = f ≫ₐ g := hF.inj B.u (by rw [hF.seq, hF.seq, ← eg, ← ef]; exact hc)
  have hs := hf.isSub hg
  have hq := B.fork.ker_isSub_iff_quot_isQuot.mp hs
  have iff' (u : P.Word) (z) : s.rank (F.put u z) = 1 ↔ W.score.rank z = W.size u.obj := by
    rw [(hF.pres u).rank, ← div_eq_mul_inv, div_eq_one_iff_eq (inv_pos.mp (hF.pres u).pos).ne']
  rw [es, et, iff', iff']
  rw [eg, iff'] at hx
  exact ⟨B.ker.rank_full (.inl hs) hx, B.quot.rank_full (.inr hq) hx⟩
