module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Warp
public import OAI.NumberTheory.RankCircuits.Torque.Prism.Spoke
public import OAI.NumberTheory.RankCircuits.Torque.Game.Jitter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)


structure Badge (S : Type) (m : ℕ) where
  rail : Rail S m
  k : S → ℤ
  θ : ℝ
  a : ℝ
  w : ℝ

@[internal] def deck (S : Obj.{0}) (m : ℕˢ) : Obj := ★(Badge S m)

/-- Rotor data with `m` lanes per chunk. -/
abbrev Rotor (S : Obj.{0}) (m : ℕˢ) : Type := deck S m

abbrev Orders (S : Obj.{0}) : Obj := S ⟶ᵢ fixed Route

@[internal] def natural (S : Obj.{0}) : Orders S := iconst _ (std Route.natural)

abbrev Shift (S : Obj.{0}) : Obj := S ⟶ᵢ fixed ℤ

abbrev Pages (m : ℕˢ) : Obj := fixed Bool ×ᵢ HFin m
abbrev Rows (m : ℕˢ) : Obj := HFin (2*m)

namespace Rotor

variable {S : Obj.{0}} {m : ℕˢ} (D : Rotor S m)

@[internal] def k : Shift S := ★(D.k)
@[internal] def a : ℝˢ := ★(D.a)

@[internal] def w : ℝˢ := ★(D.w)
@[internal] def θ : ℝˢ := ★(D.θ)
@[internal] def gap : Shift S := ★(D.rail.gap)
@[internal] def strip : HP S (Pages m) := ★(D.rail.strip)
@[internal] def bit : HP S (fixed Bool) := ★(D.rail.bit)
@[internal] def page : HP S (HFin m) := ★(D.rail.page)

@[internal] def pos (r : Orders S) : S ⟶ᵢ Rows m := ★(D.rail.pos r)
@[internal] def index : S ⟶ᵢ Rows m := ★(D.rail.index)
@[internal] def brush : Rows m ⟶ᵢ fixed ℝ := ★[c := comb](spoke c D.θ)
@[internal] def paint (r : Orders S) : Paint S := icomp D.brush (D.pos r)
@[internal] def ordered (r : Orders S) (f : Paint S) : Prop := ★(D.rail.Ordered r f)

@[internal] def encode : zMat S := ★(D.rail.encode)
@[internal] def warp : zMat S := hpShift D.page D.gap

lemma orth : hpOrth D.bit D.page := by standardize; exact D.rail.orth

lemma gap_free : hpFree D.strip D.gap := by standardize; exact D.rail.stable

lemma pos_natural : D.pos (natural S) = D.index := by
  standardize; exact Rail.pos_natural _

lemma brush_abs (i) : |D.brush i| ≤ 1 := by standardize; exact spoke_abs ..

lemma paint_abs (r) (s) : |D.paint r s| ≤ 1 := by standardize; exact spoke_abs ..


/-- Slope condition and width bounds, with unit log-overhead.
Internal, so usable in final diagnostics. -/
@[internal] def Valid (t : ℝˢ) :=
  (0 < D.θ ∧ D.θ ≤ 1 ∧ D.θ⁻¹ ≤ ScaleSeq.Q 100000) ∧
  (0 < D.a ∧ D.a ≤ 1) ∧
  t*pencilWidth ≤ D.a*m*D.θ ∧
  (1 ≤ D.w ∧ ∀ s, (m:ℝˢ) ≤ |(D.gap s:ℝˢ)| ∧ |(D.gap s:ℝˢ)| ≤ m * hexp D.w) ∧
  ★[c := comb](Teeth m c ∧ D.rail.Affine D.k)

/-- Matrix and dial size margins. -/
structure Sized : Prop where
  vol : Vol m
  width : hexp D.w ≼ₐ[pasFuel] 1
  raw : LoadsRaw D.k

variable {D} {t : ℝˢ}

namespace Valid
variable (h : D.Valid t)
include h

lemma pos : 0 < D.θ := h.1.1
lemma θ : D.θ ≤ 1 := h.1.2.1
lemma θ_inv : D.θ⁻¹ ≤ ScaleSeq.Q 100000 := h.1.2.2
lemma a_pos : 0 < D.a := h.2.1.1
lemma a : D.a ≤ 1 := h.2.1.2
lemma slope : t*pencilWidth ≤ D.a*m*D.θ := h.2.2.1
lemma one : 1 ≤ D.w := h.2.2.2.1.1
lemma lower (s) : (m:ℝˢ) ≤ |(D.gap s:ℝˢ)| := (h.2.2.2.1.2 s).1
lemma upper (s) : |(D.gap s:ℝˢ)| ≤ m * hexp D.w := (h.2.2.2.1.2 s).2

lemma teeth : ★[c := comb](Teeth m c) := by
  have l := h.2.2.2.2
  standardize with l; exact l.1
lemma affine : ★(D.rail.Affine D.k) := by
  have l := h.2.2.2.2
  standardize with l; exact l.2

lemma m_pos : 0 < m := by have t := h.teeth; standardize with t; exact t.1
lemma soften {v} (l : v ≤ t) : D.Valid v :=
  ⟨h.1,h.2.1,le_trans (mul_le_mul_of_nonneg_right l (by trop)) h.slope,h.2.2.2⟩

lemma w_load (s : D.Sized) : D.w ≼ₐ[pasFuel] 1 := by
  have e : D.w + 1 ≤ hexp D.w := by standardize; exact Real.add_one_le_exp _
  trop [h.one,s.width]

lemma gap_load (s : D.Sized) : Loads D.gap := by
  intro x
  trop [h.upper x,s.width,s.vol]

end Valid

/-- Target cost has chunk contribution `m*w/n`. -/
@[internal] def bill (D : Rotor S m) : ℝˢ :=
  (m:ℝˢ)/pencilWidth * D.w

lemma Valid.bill_pos (h : D.Valid t) : 0 < D.bill := by
  have hp : (0:ℝˢ) < m := by
    have m := h.m_pos
    standardize with m; positivity
  exact mul_pos (div_pos hp (by trop)) (zero_lt_one.trans_le h.one)

lemma Valid.bill_load (h : D.Valid t) (s : D.Sized) : D.bill ≼ₐ[pasFuel] 1 := by
  unfold bill
  trop [h.w_load s,s.vol]

end Rotor
end OAI.NumberTheory.RankCircuits.Prism
