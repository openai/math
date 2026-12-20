module
public import OAI.NumberTheory.ShaFiniteness.Initial.Invite
public import OAI.NumberTheory.ShaFiniteness.Initial.Hall
public import OAI.NumberTheory.EllipticRank.Ambient.Budget

/-!
# Choices giving a soundstage

Shared interface for the operator and initial-model implementations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init
open OAI.NumberTheory.RankCircuits Square NSA ScaleSeq OAI.NumberTheory.EllipticRank.Casting

set_option synthInstance.maxSize 4096

abbrev field (d : Script) : StationField := { K := d.K }
abbrev nf (d : Script) : NF := std (field d)
abbrev lanes (d : Script) (h : Hall) := h.I ×ᵢ d.S
abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

instance (d : Script) (h : Hall) : Nonempty (lanes d h) := ⟨ipair (Classical.choice h.ne) (Classical.choice d.ne)⟩

abbrev data (κ : ℝ) (d : Script) (h : Hall)
    (kit : (nf d).kits) (primes : HFinset hPrimes) : StageData where
  k := nf d
  kit := kit
  K0 := std κ
  n := d.n
  bar := StageSize.R.v
  L := lanes d h
  primes := primes
  q := std two

structure Setup where
  κ : ℝ
  d : Script
  h : Hall
  invites : Invites d
  big : 10^12 ≤ κ
  kit : (nf d).kits
  primes : HFinset hPrimes
  limits : StageLimits (data κ d h kit primes)
  has (p : Nat.Primes) : std p ∈ primes

abbrev Setup.stage (u : Setup) : Soundstage := ⟨_, u.limits⟩
abbrev Setup.params (u : Setup) : Params := u.stage.finish


/-- Include an embedding. With result Obj provided, ★ unfolds our NF. -/
@[internal] def fin (d : Script) (p : Nat.Primes) (v : FinEmb d.K p) : (nf d).fin (std p) :=
  ★(v)

example (d : Script) (p : Nat.Primes) (v w : FinEmb d.K p) (h : v ≠ w) :
    fin d p v ≠ fin d p w := by
  unfold fin
  standardize
  exact h

example (u : Setup) (A : HMatrix u.params.L u.params.L u.d.K) :
    u.params.mat := ★(A)

end OAI.NumberTheory.ShaFiniteness.Init
