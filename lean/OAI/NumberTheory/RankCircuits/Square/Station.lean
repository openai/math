/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Fields
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.Square.Roof
public import OAI.NumberTheory.RankCircuits.Square.Kit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace NF
variable (k : NF)

@[internal] def kits : Obj := ★(Kit k.K)
@[internal] def kitCost (w : k.kits) : ℝˢ := ★(w.cost)

/-- Real degree parameter. -/
@[internal] def dg : ℝˢ := ★((Module.finrank ℚ k.K : ℝ))
@[internal] def rd : ℝˢ := ★(rdLog k.K)
@[internal] def Ram (p : HPrime) : Prop := ★((p.val : ℤ) ∣ NumberField.discr k.K)

@[trop_trigger dg] theorem dg_ge : 1 ≤ k.dg := by
  standardize; exact_mod_cast Module.finrank_pos

@[trop_trigger rd] theorem rd_nonneg : 0 ≤ k.rd := by
  standardize; exact rdLog_nonneg _

@[trop_trigger kitCost] theorem cost_nonneg (w : k.kits) : 0 ≤ k.kitCost w := by
  standardize; exact w.nonneg
end NF

/-- Shared data across trials. -/
structure Ambient where
  k : NF
  kit : k.kits
  complex : ★(NumberField.IsTotallyComplex k.K)
  K0 : ℝˢ
  bound_K0 : 1 ≤ K0 ∧ K0 ≼ 1

attribute [trop_trigger Ambient.K0] Ambient.bound_K0

/--
* Scale `G` for HX; `sharp` alignment scale at least as fine.
* `h`, `r` intermediate scales, `r < h < G`.
* Bar length `bar` (`r`-moderate).
* Scale `u` for user parameters, prime count and log-primes.
* Digit normalization `n`; persistence `T`.
* Lane index type `L`, internally finite nonempty with no size constraint.
* Menu of retained primes.
* `roomy` controls width range (see `Rectangle.Guards`).
-/
structure Settings where
  G : Scale
  sharp : Scale
  sharp_ge : G ≤ sharp
  h : Scale
  r : Scale
  bar : ℝˢ
  u : Scale
  gaps : ⊥ < u ∧ (1 ≺ₐ[u.v] bar) ∧ 0 < bar ∧ r.Mod bar ∧ r < h ∧ h < G
  n : ℕˢ
  T : ℕˢ
  bounds : (1 ≺ₐ[sharp.v] (T : ℝˢ)) ∧ ((T : ℝˢ)^4 ≺ₐ[sharp.v] (n : ℝˢ))
  L : Obj.{0}
  [finite : HFinite L]
  [nonempty : Nonempty L]
  primes : HFinset hPrimes
  [small : u.Light primes]
  log_mod (p : HPrime) : p ∈ primes → u.Mod p.log
  q : HPrime
  q_mem : q ∈ primes
  roomy : Bool := false

namespace Settings

attribute [instance] finite nonempty small

variable (z : Settings)

instance r_small : z.r.Light z.primes :=
  ⟨by rtrop [z.gaps, z.u.light_mod z.primes]⟩

instance g_small : z.G.Light z.primes :=
  ⟨by rtrop [z.gaps, z.u.light_mod z.primes]⟩

abbrev roof : Roof z.G :=
  ⟨z.h, z.r, by rtrop [z.gaps], z.bar, by rtrop [z.gaps], z.primes, z.primes, id⟩

@[internal] abbrev Has (p : HPrime) := p ∈ z.primes

attribute [trop_trigger bar] gaps

@[trop_trigger Scale.v] theorem on_u : 1 ≺ z.u.v ∧ 1 ≺ₐ[z.u.v] z.bar := by
  rtrop [z.gaps]

@[trop_trigger Scale.v] theorem on_r :
    (z.r.v ≼ₐ[z.r.v] 1) ∧ z.r.Mod z.bar := by rtrop [z.gaps]

@[trop_trigger Scale.v] theorem on_h :
    (1 ≺ₐ[z.h.v] z.G.v) ∧ z.r < z.h := by rtrop [z.gaps]

@[trop_trigger Scale.v] theorem on_G :
    (1 ≺ z.G.v) ∧ z.h < z.G ∧ z.G ≤ z.sharp := by rtrop [z.gaps, z.sharp_ge]

@[trop_trigger Scale.v] theorem on_sharp :
    1 ≺ z.sharp.v ∧ z.G ≤ z.sharp := by rtrop [z.gaps,z.sharp_ge]

attribute [trop_trigger hnatCast] bounds

@[trop_trigger hnatCast] theorem on_n : ((n z : ℝˢ) > 0) ∧ ((z.T : ℝˢ)^4 ≺ₐ[z.sharp.v] (z.n : ℝˢ)) := by rtrop [z.bounds]

@[trop_trigger Has] theorem on_p (p : HPrime) : z.Has p → z.u.Mod p.log := z.log_mod _

theorem n_pos : 0 < z.n := by
  have h : (0 : ℝˢ) < z.n := by rtrop
  standardize with h
  exact_mod_cast h

end Settings

/-- Final compatibility conditions on parameters. -/
structure Fits (a : Ambient) (s : Settings) : Prop where
  log_dg : s.u.Mod (hlog a.k.dg)
  rd : s.u.Mod a.k.rd
  kit : s.u.Mod (a.k.kitCost a.kit)
  ram (p : HPrime) : a.k.Ram p → s.Has p

/-- Station parameters before any cold/hot HX structure. -/
structure Params extends Ambient, Settings where
  fits : Fits toAmbient toSettings

namespace Params

variable (z : Params)

/-- Field matrix on lanes. -/
abbrev mat := z.k.mat z.L z.L

/-- Entropy unit from seed. -/
@[internal, trop_unfold] def ent : ℝˢ := z.k.dg * (hcard z.L) * z.n

/-- Height unit from seed. -/
@[internal, trop_unfold] def area : ℝˢ := z.ent * z.n

end Params

@[trop_trigger hnatCast] theorem Settings.lge (z : Settings) : 1 ≤ (hcard z.L : ℝˢ) := by
  have f := z.finite; have i := z.nonempty
  standardize with f i
  let := f
  exact_mod_cast Nat.card_pos

end OAI.NumberTheory.RankCircuits.Square
