module

import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Seed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Arena
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.RectReads

/-!
# Overlaying a passive plate, a wave and active slits

Root reading in **one depth** w. The top pressure upper bound
used only on the graded wave. It pays the cost of ink covering
the seed slits.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open _root_.MeasureTheory ProbabilityTheory Annuli.Baseline Finset
open scoped NNReal BigOperators

variable {I B : Type}

/-- Active and passive points for the final pressure test (graded). -/
structure Surge (a : Arena) (I : Type) where
  l : ℝ
  v : ℝ≥0
  beam : I → a.Y
  front : I → a.X

namespace Surge

variable {a : Arena} (s : Surge a I)

def point (σ α : ℝ) (i : I) : a.Z :=
  a.P.mul (BT.shift (s.front i) (σ * s.l * α)) (s.beam i)

/-- Front advances over a whole rail through the target range. -/
def Advances (r : I → ℝ → a.A) (σ δ Q : ℝ) : Prop :=
  ∀ i, ∀ t ∈ Set.Icc 0 Q, ∃ c : ℝ,
    a.H.strip c (-(σ * (s.l-δ)) * t) (r i t) ≤ s.front i

/-- Graded top pressure upper estimate. -/
def Quotes (n U σ T D : ℝ) : Prop :=
  ∀ α ∈ Set.Icc (T/2) (5*T/2), ∃ z : a.Z, 0 ≤ z ∧ (∀ i, s.point σ α i ≤ z) ∧
    rk z ≤ n * U * (s.l * (α^2 + s.v)/2 + D)

end Surge


abbrev PlateRooms (a : Arena) (B : Type) (w : PosReal) :=
  B → RectReader Glass (a.act w) (a.mix w)

variable {a : Arena} {w : PosReal}

namespace PlateRooms

variable (p : PlateRooms a B w)

abbrev law (b : B) : Measure Scores := (p b).law

/-- Plate certificate. `g` raw marker score per leg;
`π` bundle grouping (finite tests). -/
structure Ready (s : Surge a I) (g : I → Score a.B) (π : I → B)
    (σ C η : ℝ) : Prop where
  common_rect b b' x (e : Set ℝ) : MeasurableSet e →
    (p b).rect x (Glass.p ⁻¹' e) = (p b').rect x (Glass.p ⁻¹' e)
  common_p b b' : (p.law b).map Prod.fst = (p.law b').map Prod.fst
  prob b : IsProbabilityMeasure (p.law b)
  close b : Close C η (p.law b)
  raw b : MeasurePreserving (fun t => t.2.1) (p.law b) (gaussianReal 0 1)
  seed b : MeasurePreserving (fun t => t.2.2) (p.law b) (gaussianReal 0 s.v)
  raw_reads i {f : ℝ → a.A} {x} :
    (a.I.reader (g i).grid).Reads f x →
      (p (π i)).Reads (fun t => a.H.rect w (f t.r)) (a.D.rect w x)
  beam_reads i (x : a.X) :
    (p (π i)).Reads (fun t => BTWin.clip 0 w (BT.shift x (σ * s.l * t.y)))
      (BTWin.clip 0 w (a.P.mul x (s.beam i)))

def till (r : I → ℝ → a.A) (π : I → B) : Till I B (a.act w) (a.mix w) :=
  ⟨π, fun i t => a.H.rect w (r i t), p⟩

end PlateRooms

open scoped Classical

namespace PlateRooms

variable [Fintype I]
variable (p : PlateRooms a B w)

/-- An internal-block transaction, in root coordinates.
σ vertical unit, u rank per unit width, U=uσ. -/
structure Overlay (r : I → ℝ → a.A) (d : I → I → ℝ) (s : Surge a I)
    (g : I → Score a.B) (π : I → B)
    (n u σ δ ρ H D ε C η T : ℝ) : Prop where
  u_pos : 0 < u
  scale : 0 < σ
  row : 0 ≤ δ
  rho : 1 ≤ ρ
  count : (Fintype.card I : ℝ) = n
  time : 0 ≤ T
  span : σ * C * (3*T) ≤ w
  curve : (ρ - 1) * δ * (3*T)^2 ≤ ε
  rail i : Rail (r i) (3*T) u
  mono i : Monotone (r i)
  matches_rail : (p.till r π).Matches n d (u*σ) w ρ δ (3*T)
  room : Ready p s g π σ C η
  bounded i : ∑ j with π j ≠ π i, d i j ≤ 2 * H
  advances : s.Advances r σ δ (3*T)
  quotes : s.Quotes n (u*σ) σ T D
  rate : δ ≤ s.l
  high : s.l ≤ C
  variance : (s.v:ℝ) ≤ C

namespace Overlay

variable {p} {r : I → ℝ → a.A} {d : I → I → ℝ} {s : Surge a I}
  {g : I → Score a.B} {π : I → B} {n u σ δ ρ H D ε C η T : ℝ}
variable (h : Overlay p r d s g π n u σ δ ρ H D ε C η T)
include h

lemma good : (p.till r π).Good (δ/(2*n)) (w/(n*(u*σ)*ρ)) (3*T)
    ((p.till r π).χ n d) where
  prob := h.room.prob
  mono i := (a.H.rect_mono w).comp (h.mono i)
  v₀ := div_nonneg w.property.le (mul_nonneg
    (mul_nonneg h.matches_rail.n_pos.le h.matches_rail.unit.le) h.matches_rail.rho.le)
  nn := h.matches_rail.χ_nonneg
  common_rect := h.room.common_rect
  common_p := h.room.common_p
  constant := h.matches_rail.constant
  single f b z _ := h.matches_rail.single f b z

lemma l₀ : 0 ≤ s.l := h.row.trans h.rate

lemma area (α : ℝ) (i : I) (y : ℝ) :
    (u * σ) * ((s.l+δ)/2 * drop T α y ^ 2) ≤
    w * rk (a.H.rect w (r i (drop T α y)) ⊓
      BTWin.clip 0 w (BT.shift (s.front i) (σ * s.l * (α+y)))) := by
  have hb := drop_range h.time α y
  let b := drop T α y
  change b ∈ _ at hb
  rcases hb.1.eq_or_lt with hb₀|hb₀
  · change _ * (_ * b ^ _) ≤ _
    rw [← hb₀, zero_pow (by decide), mul_zero, mul_zero]
    exact mul_nonneg w.property.le (rk_nonneg _)
  let d₀ := σ * (s.l-δ)
  have hd₀ : 0 ≤ d₀ := mul_nonneg h.scale.le (sub_nonneg.mpr h.rate)
  let l := σ * s.l
  have hl : 0 ≤ l := mul_nonneg h.scale.le h.l₀
  let z := l * b
  have hz : z ≤ w := calc
    _ ≤ l * (3*T) := mul_le_mul_of_nonneg_left hb.2 hl
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.high h.scale.le) (hb.1.trans hb.2)).trans h.span
  let X := BT.shift (s.front i) (l*(α+y))
  have hit (t) (ht : t ∈ Set.Icc 0 b) :
      a.H.rect w (r i t) ⊓ BTWin.pref 0 w (z - d₀*t) ≤ BTWin.clip 0 w X := by
    have upper : z - d₀*t ≤ w := (sub_le_self _ (mul_nonneg hd₀ ht.1)).trans hz
    have lower : 0 ≤ z - d₀*t :=
      sub_nonneg.mpr (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ h.row) h.scale.le)
        ht.2 ht.1 hl)
    rw [BTWin.le_def, gate_val a.H _ _ ⟨lower,upper⟩, BTWin.val_val_clip, sup_comm,
      ← sup_inf_assoc_of_le _ (le_shift _ w.property.le)]
    refine le_inf ?_ ((a.H.strip_le lower _).trans (shift_mono le_rfl upper))
    obtain ⟨c,hc⟩ := h.advances i t ⟨ht.1,ht.2.trans hb.2⟩
    have hcz := (shift_mono hc (le_refl z)).trans
      (shift_mono le_rfl (mul_le_mul_of_nonneg_left (drop_le hb₀) hl))
    change BT.shift (a.H.strip c (-d₀*t) _) z ≤ X at hcz
    rw [a.H.shift_strip, neg_mul, add_comm (-_), ← sub_eq_add_neg] at hcz
    rcases le_total (c+z) 0 with e|e
    · rw [← a.H.sup_strip_left e, shift_zero]
      exact sup_le (le_sup_of_le_right hcz) le_sup_left
    exact le_sup_of_le_right ((a.H.strip_mono_left e _ _).trans hcz)
  have bank := (h.rail i).bank a.H (hb.1.trans hb.2) h.u_pos.le w
  have est := bank.area hd₀ hz hb hit
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left est w.property.le)
  rw [← mul_assoc (w:ℝ), mul_div_cancel₀ _ w.property.ne']
  dsimp [d₀,z,l,b]
  ring

lemma credit (α) (i : I) :
    (u * σ) * ((s.l+δ)/2 * dropSq T α s.v) ≤
    w * rk ((p.till r π).cell (seed (3*T) α) i ⊓ BTWin.clip 0 w (s.point σ α i)) := by
  let b := π i
  have input : Admissible (3*T) (seed (B := B) (3*T) α) :=
    ⟨fun _ => (drop_mono T α).measurable.comp measurable_snd.snd,
     fun _ _ => drop_range h.time .., fun _ _ _ => drop_mono ..⟩
  have hread := h.good.reads input i
  have hx := hread.inf (h.room.beam_reads i (BT.shift (s.front i) (σ * s.l * α)))
  simp only [shift_shift, ← mul_add] at hx
  have hy : MeasurePreserving Glass.y (p b).law _ := h.room.seed b
  exact ((((drop_avg h.time α s.v).comp hy).mul _).mul _).le
    ((Avg.mk hx.integrable hx.rk_eq.symm).mul w) fun _ => h.area α i _


lemma paid [Fintype B] [Nonempty B] :
    (p.till r π).Paid H D ε η C T n (u*σ) w ρ δ s.l s.v where
  count := h.count
  n_pos := h.matches_rail.n_pos
  unit := h.matches_rail.unit
  depth := w.property
  rho := h.rho
  row := h.row
  curve := h.curve
  rate := h.l₀
  rate_le := h.high
  variance := h.variance
  rules := ⟨_, h.good.laws, h.matches_rail.χ_le H h.count h.bounded⟩
  close := h.room.close
  raw := h.room.raw
  seedLaw := h.room.seed
  ink α ha := by
    obtain ⟨z,hz,hp,he⟩ := h.quotes α ha
    refine ⟨_, le_trans ?_ he, h.credit α⟩
    have : (⨆ i, BTWin.clip 0 w (s.point σ α i)) ≤ BTWin.clip 0 w z :=
      iSup_le fun i => BTWin.monotone_clip _ _ (hp i)
    refine le_trans (mul_le_mul_of_nonneg_left (rk_mono this) w.property.le) ?_
    rw [BTWin.len_eq, a.zeroZ, sub_zero, BTWin.val_val_clip]
    exact rk_mono (sup_le inf_le_left hz)

lemma target_eq {f} (hf : Monotone (f : ℝ → ℝ)) (θ) (i) (x)
    (hx : (a.I.reader (g i).grid).Reads (fun t => r i (θ+f t)) x) :
    (p.till r π).cell (target f θ) i = a.D.rect w x := by
  have hread := h.room.raw_reads i hx
  exact ((p.till r π).read (h.good.mono i)
    (measurable_const.add (hf.measurable.comp measurable_snd.fst))
    (fun _ _ h₁ => add_le_add le_rfl (hf h₁.2.1.le))).unique hread

/-- Internal charge estimate, applicable when actual loss dominates waste. -/
theorem internal [Fintype B] [Nonempty B] {N R} (m : Mesh R H D ε η C T N)
    {f} (hf : Clip f R η) {loss : ℕ → ℝ}
    (hx : ∀ k ∈ range N, ∃ x : I → a.C, w * waste (fun i => a.D.rect w (x i)) ≤ loss k ∧
      ∀ i, (a.I.reader (g i).grid).Reads
        (fun t => r i (Annuli.Baseline.shift T N k + f t)) (x i)) :
    𝔼 k ∈ range N, (n*(u*σ)*ρ*δ * Annuli.Baseline.shift T N k ^ 2 -
      2 * loss k) ≤ n*(u*σ)*ρ * (2*(D + 2*ε) - δ * m2 f) := by
  refine le_trans (expect_le_expect ?_) (h.paid.internal m hf)
  intro k hk
  obtain ⟨x,hx,hread⟩ := hx k hk
  rw [← funext (fun i => h.target_eq hf.mono _ _ _ (hread i))] at hx
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hx (by norm_num)) _

end Overlay
end PlateRooms
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
