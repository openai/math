module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt
public import OAI.NumberTheory.ShaFiniteness.Fee.Defs
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth Pas
open OAI.NumberTheory.RankCircuits.Square (Stamp Slot)

/-- Stamps used in the budget. -/
def CoreStamp (s : Stamp) : Prop := s.a = s.t ∧ s.ell = 1/10

namespace Gauge
variable {D : Script}

structure Ramp (_ : Gauge D) where
  slot : Stamp
  N : ℕ
  [pos : NeZero N]
  thinner : Fin N → Option Stamp
  thin i s : thinner i = some s → s.Thin slot

attribute [instance] Ramp.pos

namespace Ramp
variable {g : Gauge D} (r : g.Ramp)

def order : ℕˢ := Slot.m (std r.slot) D.n

/-- Thinner order (the threshold) by column. -/
def l : HFin g.J ⟶ᵢ fixed ℕ :=
  ★[b := bucket r.N g.J, n := D.n](fun j ↦
    (r.thinner (b j)).elim 0 (fun s ↦ s.m n))

def slack (D : Script) : ℝ := (1 + rdLog D.K)⁻¹

lemma slack_pos (D : Script) : 0 < slack D := by
  rw [slack]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (rdLog_nonneg _))

lemma slack_le (D : Script) : slack D ≤ 1 := by
  rw [slack]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (rdLog_nonneg _))


structure Eligible : Prop where
  core : CoreStamp r.slot
  padding : 2 * r.order ≤ g.J
  dvd : std r.N ∣ g.J
  mono {j j'} : hval j ≤ hval j' → r.l j ≤ r.l j'
  edge {j} : g.J ≤ 2 * hval j → r.l j = r.order
  ramp {j j'} : hval j ≤ hval j' →
    (r.l j' : ℝˢ) - r.l j ≤ (hval j' : ℝˢ) - hval j + std (slack D) * r.order

open Classical in
def probe (h : g.OK) : Fee.Probe D where
  N := r.N
  block := icomp (bucket r.N g.J) (hpGet g.port)
  thinner := r.thinner
  A := g.G 0
  B := g.B
  extra := Finset.image g.extra (Finset.range (Module.finrank ℚ D.K + 1))
  okA σ := ⟨h.Ggood 0 σ, h.Gpure 0 σ⟩
  okB σ := ⟨h.Bgood σ, h.Bpure σ⟩
  okExtra x hx := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact fun σ ↦ ⟨h.extraGood i σ, h.extraPure i σ⟩
  inv₁ := h.BG
  inv₂ := h.GB

def fee (h : g.OK) : Fee D := ⟨r.slot, some (r.probe h)⟩

lemma valid_top (h : g.OK) : (r.fee h).Valid ⊤ where
  mem := Menu.mem_top _
  thinner hp := by
    cases hp
    exact fun i s he ↦ ⟨Menu.mem_top _, r.thin i s he⟩

end Ramp
end Gauge

structure Opening (C : ℝ) (D : Script) (fee : Fee D → ℝ) : Prop where
  ordinary {s} : CoreStamp s → fee (.ordinary s) ≤ C * s.t
  ramp (g : Gauge D) (h : g.OK) (r : g.Ramp) :
    r.Eligible → fee (r.fee h) ≤ C * sts ((g.J : ℝˢ) / D.n)

end OAI.NumberTheory.ShaFiniteness
