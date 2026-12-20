/- Changed for OAI.NumberTheory.EllipticRank: geometric layer -/
module
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Exchange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

lemma no_later (p) {h x : ℝˢ} (mh : z.G.Mod h) (pos : 0 < z.G.res h)
    (l : h ≤ₐ[z.G.v] x) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧ ∀ c : z.Cell p, c.height (d c) ≤ x := by
  let b := min h (x-1/z.n)
  have e : b =ₐ[z.G.v] h := by unfold b; trop
  have bp : 0 ≤ b := by rtrop
  exact ⟨z.pulse p b,z.plays_of_beats (fun c => (z.beats_pulse bp p c).trans e) mh,
    fun c => (z.pulse_est bp c).2.trans (add_le_of_le_sub_left (by
      have k : c.tick / c.freq / z.n ≤ 1/z.n := by trop
      unfold b; linear_combination k + min_le_right h (x-1/z.n)))⟩

lemma no_earlier (p) {h x : ℝˢ} (mh : z.G.Mod h) (pos : 0 ≤ₐ[z.G.v] h)
    (l : x ≤ₐ[z.G.v] h) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧ ∀ c : z.Cell p, x ≤ c.height (d c) := by
  let b := max (max h 0) x
  have e : b =ₐ[z.G.v] h := by unfold b; trop
  have bp : 0 ≤ b := (le_max_right ..).trans (le_max_left ..)
  exact ⟨_,z.plays_of_beats (fun c => (z.beats_pulse bp p c).trans e) mh,
    fun c => (le_max_right ..).trans (z.pulse_est bp c).1⟩
variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

include hs

variable {h x : ℝˢ} (mh : z.G.Mod h)
include mh

lemma pulse_low (pos : 0 < z.G.res h) (l : h*s.b ≤ₐ[z.G.v] x) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧
      ∀ c : z.Cell p, c.Lit s → c.height (d c) * c.pitch s ≤ x := by
  have r := l.mul_right_nonneg (show 0 ≤ s.b⁻¹ by trop) (by trop)
  rw [mul_inv_cancel_right₀ s.b_pos.ne',← div_eq_mul_inv] at r
  obtain ⟨d,u,q⟩ := z.no_later p mh pos r
  exact ⟨d,u,fun c k =>
    (mul_le_mul_of_nonneg_left (k.pitch hs).2.le (by trop)).trans
      ((le_div_iff₀ s.b_pos).mp (q c))⟩

lemma pulse_high (pos : 0 ≤ₐ[z.G.v] h) (l : x ≤ₐ[z.G.v] h*s.a) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧
      ∀ c : z.Cell p, c.Lit s → x ≤ c.height (d c) * c.pitch s := by
  have r := l.mul_right_nonneg (show 0 ≤ s.a⁻¹ by trop) (by trop)
  rw [mul_inv_cancel_right₀ s.a_pos.ne',← div_eq_mul_inv] at r
  obtain ⟨d,u,q⟩ := z.no_earlier p mh pos r
  exact ⟨d,u,fun c k =>
    ((div_le_iff₀ s.a_pos).mp (q c)).trans
      (mul_le_mul_of_nonneg_left (k.pitch hs).1.le (by trop))⟩

include hp

lemma ballast_le_roll {a : Mode} {e} (pos : 0 < z.G.res h)
    (l : h*s.b ≤ₐ[z.G.v] z.fare p e - s.t * p.log * a.flag) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧
      z.ballast e ◃ z.berth s a ≤ z.gust d ◃ z.berth s a := by
  have k := (z.ask_approx hp s).mul_right (show z.G.Mod a.flag by trop)
  obtain ⟨d,u,q⟩ := z.pulse_low (p := p) hs mh pos
    (show h*s.b ≤ₐ[z.G.v] (z.fare p e - z.ask p s * a.flag) by trop)
  exact ⟨d,u,z.ballast_vs_gust (fun c g => le_sub_iff_add_le'.mp (q c g))⟩

lemma roll_le_ballast {a : Mode} {e : ℕˢ}
    (l : z.fare p e + s.t * p.log * a.flag ≤ₐ[z.G.v] h*s.a) :
    ∃ d : z.Pulse p, z.Plays d (z.G.res h) ∧
      z.gust d ◃ z.berth s a ≤ z.ballast e ◃ z.berth s a := by
  have pos : 0 ≤ₐ[z.G.v] h := by trop [z.fare_nonneg p e]
  have k := (z.ask_approx hp s).mul_right (show z.G.Mod a.flag by trop)
  obtain ⟨d,u,q⟩ := z.pulse_high (p := p) hs mh pos
    (show z.ask p s * a.flag + z.fare p e ≤ₐ[z.G.v] h*s.a by trop)
  exact ⟨d,u,z.gust_vs_ballast q⟩

end Params
end OAI.NumberTheory.RankCircuits.Square
