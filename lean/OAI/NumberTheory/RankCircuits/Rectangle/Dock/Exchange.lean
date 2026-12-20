/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Score
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
section
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

def tax (a : Gauge) : ℤ :=
  if a.shape = 2 then 0 else P.e X.j * (X.m:ℤ)

lemma balance (a : Gauge) (x y : ℤ)
    (h : X.tax a ≤ (P.e X.j : ℤ) * x + y) :
    (P.pp^x * P.uu^y) ◉ X.berth a ≤ X.berth a := by
  rw [tax] at h
  split at h
  · rename_i t
    rw [berth,t,shift_comm,shift_le_shift]
    exact P.ratio_pp_uu _ _ h
  · exact P.pp_uu (X.on_berth _) h

lemma transfer_P (a : Gauge) (x : ℤ) (d : ℕ)
    (h : X.tax a + d ≤ (P.e X.j : ℤ) * x) :
    P.pp^x ◉ X.berth a ≤ P.uu^d ◉ X.berth a := by
  rw [← shift_le_shift (P.uu^d)⁻¹,shift_inv,←shift_mul,mul_comm,
    ←zpow_natCast,←zpow_neg]
  exact X.balance _ _ _ (by omega)

lemma transfer_U (a : Gauge) (x : ℤ) (d : ℕ)
    (h : X.tax a + (P.e X.j : ℤ) * x ≤ d) :
    P.uu^d ◉ X.berth a ≤ P.pp^x ◉ X.berth a := by
  rw [← shift_le_shift (P.pp^x)⁻¹,shift_inv,←shift_mul,
    ←zpow_natCast,←zpow_neg]
  exact X.balance _ _ _ (by rw [mul_neg]; omega)
end Cabin

end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

namespace Cell
variable {z}
@[internal] def tax (c : z.Cell p) (s : Slot) (a : Mode) := ★((c.room s).tax a)

lemma Lit.score_tax {c : z.Cell p} {s} (h : c.Lit s) (a) :
    c.score s (c.tax s a) = z.ask p s * a.flag := by
  rw [Mode.flag]; split
  · rename_i t
    rw [mul_zero,show c.tax s a = 0 by astd with t; exact ite_eq_left t, score]
    simp
  · rename_i t
    rw [mul_one,show c.tax s a = c.tempo s * c.panes s by
      astd with t; exact ite_eq_right t,h.score_m]
end Cell

lemma through_lit {s} {K L : z.soil p}
    (target : z.ghost s ≤ L) (on : ∀ c : z.Cell p, c.Lit s → K ≤ₗ[c] L) : K ≤ L := by
  rw [pointwise]; intro c; by_cases h : c.Lit s
  · exact on c h
  · rw [point_mem]; exact fun _ _ => (z.ghost_all h _).mono target

lemma ghost_wind_berth (s a) (u : z.Wind p) : z.ghost s ≤ u ◃ z.berth s a := by
  rw [←z.ghost_wind s u]; exact u.mono (z.ghost_le ..)

variable {s : Slot} {a : Mode} {d : z.Pulse p} {x : ℤˢ}


lemma ballast_vs_gust (h : ∀ c : z.Cell p, c.Lit s →
    z.ask p s * a.flag + c.height (d c) * c.pitch s ≤ z.fare p x) :
    z.ballast x ◃ z.berth s a ≤ z.gust d ◃ z.berth s a := by
  refine z.through_lit (z.ghost_wind_berth ..) (fun c k => ?_)
  specialize h c k
  rw [←k.score_tax,←c.score_nat,←c.score_add,←c.score_tempo s,c.score_le] at h
  astd with h; simp only [lane_reduce]
  exact (c.room s).transfer_P a _ _ h

lemma gust_vs_ballast (h : ∀ c : z.Cell p, c.Lit s →
    z.ask p s * a.flag + z.fare p x ≤ c.height (d c) * c.pitch s) :
    z.gust d ◃ z.berth s a ≤ z.ballast x ◃ z.berth s a := by
  refine z.through_lit (z.ghost_wind_berth ..) (fun c k => ?_)
  specialize h c k
  rw [←k.score_tax,←c.score_nat,←c.score_tempo s,←c.score_add,c.score_le] at h
  astd with h; simp only [lane_reduce]
  exact (c.room s).transfer_U a _ _ h

end Params

theorem flag_canon : Mode.canon.flag = 1 := by standardize; simp

@[trop_trigger Mode.flag] theorem flag_le (a : Mode) : 0 ≤ a.flag ∧ a.flag ≤ 1 := by
  rw [Mode.flag]; split <;> norm_num

end OAI.NumberTheory.RankCircuits.Square
