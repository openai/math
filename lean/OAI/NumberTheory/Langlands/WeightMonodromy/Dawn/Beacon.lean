module

public import OAI.NumberTheory.Langlands.Search.Ignite
public import OAI.NumberTheory.Langlands.Search.ResponseDef
public import OAI.Probability.Langlands.ProbabilityDefs

/-!
# One-dimensional placement contract

Unit-amplitude signals on slots. `G` finite labels; `P` physical fundamental length;
`A` total fundamental length. `ℓ` slot length and `u` vertical order as a fraction
of capacity. This file states simple score laws we need. For positive placement
(at large physical positions), overlap laws only concern nearby slots of one label,
and interaction with reserves only concerns slots far away from the fundamental band.
We count reserve mass per label.

`Paid` asks for old price plus pitches plus a sharp price on new spikes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
open Search Real

structure Beacon (L G : Type) [CompleteLattice L] where
  P : ℝ
  sig : G → ℝ → ℝ → ℝ → Score L

namespace Beacon

open Probability.Langlands

variable {L G : Type} [CompleteLattice L] [Fintype G]
  (b : Beacon L G)

def A := Fintype.card G * b.P

structure Valid (ℓ u : ℝ) : Prop where
  pos : 0 < ℓ
  short : ℓ ≤ 1/10
  u_pos : 0 < u
  u_le : u ≤ 1

/-- Reserve membership, within a fundamental band, bounded fill fraction. -/
def Held (w : ℝ) (f : Score L) : Prop :=
  ∃ (g : G), ∃ z ℓ, Valid ℓ w ∧ 0 ≤ z ∧ z+ℓ ≤ b.P ∧ f = b.sig g z ℓ w

variable [Ranked L] [CutOK L]

structure Geometry : Prop where
  P_large : 1/2 ≤ b.P
  den_pos : 0 < den L
  range {ℓ u} : Valid ℓ u → ∀ g z, (b.sig g z ℓ u).InRange 0 1
  split {ℓ u} : Valid ℓ u → ∀ g z, Split (b.sig g z ℓ u)
  mean {ℓ u} : Valid ℓ u → ∀ g z,
    (b.sig g z ℓ u).mean = den L * (u/b.A) * ℓ / 2
  call {ℓ u} : Valid ℓ u → ∀ g z a, 0 ≤ a →
    callPayoff (b.sig g z ℓ u).law a / den L = response (fun _ : Ax 0 => (u/b.A)*ℓ) a
  halve {ℓ u} : Valid ℓ u → ∀ g z,
    b.sig g z ℓ u = b.sig g z (ℓ/2) u + b.sig g (z+ℓ/2) (ℓ/2) u
  pair {ℓ u} : Valid ℓ u → ∀ g x y, |x-y| ≤ ℓ →
    (b.sig g x ℓ u).pair (b.sig g y ℓ u) = den L * (u/b.A) * (ℓ-|x-y|) / 3
  grid {ι : Type} [Finite ι] {ℓ u} : Valid ℓ u → ∀ g c (x : ι → ℝ),
    (∀ i, x i ∈ Set.Icc (c-ℓ) c) →
    Grid.Cogrid (fun i => b.sig g (x i) ℓ u)
  captures {ℓ u t v} : Valid ℓ u → Valid t v → ∀ g x y, y ≤ x → x+ℓ ≤ y+t →
    (b.sig g x ℓ u).mean * (1-u/v) ≤ (b.sig g y t v).pair (b.sig g x ℓ u)
  separate {ℓ u w} : Valid ℓ u → u+w ≤ 1 → ∀ g x, b.P ≤ x →
    ∀ R, (∀ f ∈ R, b.Held w f) →
    gridTogether (b.sig g x ℓ u) R ∧ ∀ f ∈ R, f.pair (b.sig g x ℓ u) = 0

variable {n : ℕ} (p : Cfg 0 n)

/-- Physical spike length. -/
def D := b.A * p.δ

def bump (g : G) (z : ℝ) := b.sig g z (b.D p) p.y0

def reserveWidth (n : ℕ) := b.P / N n
def reserveFill (n : ℕ) : ℝ := 1 - 1 / (N n : ℝ)

structure Clear : Prop where
  c_pos : 0 < p.c
  spike : Valid (b.D p) p.y0
  reserve : Valid (b.reserveWidth n) (reserveFill n)
  slack : p.y0 + reserveFill n ≤ 1
  near : p.y0 / reserveFill n ≤ tolerance n
  card : Fintype.card G * N n ≤ T 0 n

variable {S : Type} [CompleteLattice S] [Ranked S]
  (H : Score L → Score S) (h : S → EReal) (W : ℝ)

/-- Prices: W is money unit. -/
structure Prices : Prop where
  moves {ℓ u} : Valid ℓ u → ∀ g z, ∃ M, Moves H h 0 n M (b.sig g z ℓ u)
  rich (g z) : ∃ f, Proxy 0 n (b.bump p g z) f ∧
    ∀ X, z ≤ X → Budgeted H h p.Λ f (p.m * (W * exp X) * (1 + tolerance n))

def Echoes : Prop :=
  ∀ ℓ u, Valid ℓ u → ∀ e,
    Broadcast H h (W * u / b.A)
      (fun g z => b.sig g z ℓ u) (fun z => b.sig e z ℓ u)

structure Paid (x : Tray 0 n L) : Prop extends Prices b p H h W where
  echoes : Echoes b H h W
  old (l s) : ∃ g z, x.spike l s = b.bump p g z
  proxy (l s) : Proxy 0 n (x.spike l s) (x.proxy l s)
  cheap (l s) : Cheap H h (x.proxy l s) (tailBase 0 n ^ 2)

variable [Nonempty G] {b}

omit [Nonempty G] in
lemma Geometry.P_pos (hb : b.Geometry) : 0 < b.P := by linarith [hb.P_large]

lemma Geometry.P_le (hb : b.Geometry) : b.P ≤ b.A := by
  apply le_mul_of_one_le_left hb.P_pos.le
  exact_mod_cast Fintype.card_pos

lemma Geometry.A_pos (hb : b.Geometry) : 0 < b.A :=
  hb.P_pos.trans_le hb.P_le

lemma Geometry.linear_le (hb : b.Geometry) {ℓ u} (hv : Valid ℓ u) : u/b.A * ℓ ≤ 1 := by
  rw [div_mul_eq_mul_div, div_le_one hb.A_pos]
  exact (mul_le_of_le_one_left hv.pos.le hv.u_le).trans (by
    linarith [hv.short,hb.P_large,hb.P_le])

end Beacon
end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
