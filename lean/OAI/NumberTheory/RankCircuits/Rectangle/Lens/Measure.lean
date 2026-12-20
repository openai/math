/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Twin
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A} {s t : Stamp} {k : ℕ}

lemma LensMatch.len (h : A.LensMatch s t k) (c : A.Chip) :
    c.P.len ((c.room s).lock (c.room t)) ((c.room s).lat ⊓ (c.room t).lat) =
      c.P.len (c.P.pp^(s.m n) ◉ (c.room t).lat) (c.room t).lat := by
  by_cases l : c.Lit t
  · unfold WPrism.len
    rw [Cabin.lock_vol (h.lt l),(h.on l).2.1]
  · obtain ⟨x,y⟩ := h.off l
    have b : (c.room t).lat = (c.room t).ghost := by
      rw [Cabin.lat_off y,(c.room t).ghost_off y]
    rw [Cabin.lock_off x y,b,Cabin.ghost_shift,c.P.len_zero le_top,c.P.len_zero le_rfl]

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Pairing
variable (h : z.Pairing s t p k)
include h

lemma vol_joint_exact :
    z.vol (z.joint (p := p) s t) (z.freejoint s t) =
      z.vol (z.ballast (s.m z.n) ◃ z.plain (p := p) t) (z.plain t) := by
  unfold vol
  apply congrArg
  funext c
  unfold density
  apply congrArg (fun a => a / c.freq / z.area)
  have f := h.fit
  astd with f; simp only [Atlas.len,lane_reduce,zpow_natCast]
  exact congrArg (_ * ·) (f.len c)

lemma vol_joint :
    z.vol (z.joint (p := p) s t) (z.freejoint s t) =ₐ[z.G.v]
      s.t * t.nu * p.log := by
  have hs := h.low; have ht := h.high; have hp := h.has
  have m : z.G.Mod (z.load (s.m z.n)) := by
    unfold load; rw [hintCast_hnatCast]
    exact show z.G.Mod (z.runs _) from by trop
  rw [h.vol_joint_exact,← z.debt_eq (z.ballast_le_nat ..),mul_right_comm]
  exact (z.debt_ballast hp ht m _).trans ((z.ask_approx hp s).mul_right (by trop))

end Pairing

end Params
end OAI.NumberTheory.RankCircuits.Square
