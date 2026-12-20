/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Totals
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Drizzle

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

open Classical

def altitude (s : Stamp) (c : A.Chip) : ℝ :=
  if c.Lit s then (c.freq s)⁻¹ else 0

lemma altitude_clip {s : Stamp} (e : s.b ≤ b) :
    s.toBand.mu - A.measure.eval (A.altitude s) ∈ Set.Icc 0 (2 * (A.g.err / s.a)) := by
  let f (i) := (rho p (A.g.lap s.toBand i) * (A.g.cell i).b)⁻¹
  have t : A.altitude s = (fun c => if A.Fog s.a s.b c then f c.i else 0) := by
    funext c; rw [altitude,Chip.fog_lit]
    split
    · rw [Chip.freq,Chip.slot_lap ‹_› e]
    · rfl
  rw [t,A.fog_sum s.toBand f]
  convert A.g.clip_mu (Chip.slim _ s) using 3
  rename_i i _
  dsimp [f]
  field_simp [(A.g.cell i).pos'.ne']

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def altitude (s : Slot) (c : z.Cell p) := ★[A := z.atlas p](A.altitude s c)

variable {s : Slot}

lemma altitude_mass (hs : z.Live s) :
    heval (z.cloud p) (z.altitude s) =ₐ[z.G.v] (s.a⁻¹ - s.b⁻¹) := by
  obtain ⟨l,r⟩ : let d := s.a⁻¹ - s.b⁻¹ - heval (z.cloud p) (z.altitude s)
                 0 ≤ d ∧ d ≤ 2*(z.dust p / s.a) := by
    have e : s.b ≤ z.bar := by trop
    astd with e
    exact a₀.altitude_clip e
  trop


lemma altitude_total (hp : z.Has p) (hs : z.Live s)
    {d : ℝˢ} (md : z.G.Mod d) (f : z.Cell p → ℝˢ) (hf : Native f)
    (on : ∀ c : z.Cell p, c.Lit s → f c =ₐ[z.G.v] d / c.pitch s)
    (off : ∀ c : z.Cell p, ¬ c.Lit s → f c =ₐ[z.G.v] 0) :
    heval (z.cloud p) f =ₐ[z.G.v] d * (s.a⁻¹ - s.b⁻¹) := by
  have := z.mod_cloud hp
  refine (fun (h : heval (z.cloud p) f =ₐ[z.G.v] _) => h.trans) ?_ ((z.altitude_mass (p := p) hs).mul_left md)
  rw [← eval_mulNative (f := z.altitude (p := p) s) (hf := by standardize; exact ⟨_,fun _ => rfl⟩)]
  apply eval_aeqNative _ (z.G.mod_mass (z.cloud p)) hf (by standardize; exact ⟨_,fun _ => rfl⟩)
  intro (c : z.Cell p) _
  by_cases h : c.Lit s
  · rw [show z.altitude s c = (c.pitch s)⁻¹ by astd with h; exact ite_eq_left h,
      ← div_eq_mul_inv]
    exact on c h
  · rw [show z.altitude s c = 0 by astd with h; exact ite_eq_right h, mul_zero]
    exact off c h


end Params
end OAI.NumberTheory.RankCircuits.Square
