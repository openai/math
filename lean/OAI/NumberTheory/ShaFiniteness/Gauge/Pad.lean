module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Basic
public import OAI.NumberTheory.ShaFiniteness.Op.Space
public import OAI.NumberTheory.ShaFiniteness.Op.Block

/-!
# Padding ports
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Gauge
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open Pas
variable {D : Script} {g : Gauge D}

structure Pad (g : Gauge D) where
  R : ℕ
  enough : Module.finrank ℚ D.K < R
  port : HP D.S (fixed (Fin R))
  orth : hpOrth port g.port

theorem smallPort (g : Gauge D) (h : Room D.S D.n) : SmallPort (HFin g.J) D.n := by
  constructor <;> rw [hcard_hFin]
  · have d := h.dyadic
    have hs : Nonempty D.S := inferInstance
    suffices ∀ _ : HP D.S (HFin g.J), PowTwo g.J from this g.port
    standardize with hs d
    obtain ⟨k,e⟩ := d
    intro x
    rw [Nat.card_congr (x.split (x.get hs.some)),Nat.card_prod,Nat.card_fin] at e
    obtain ⟨l,-,a⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (dvd_of_mul_right_eq _ e)
    exact ⟨l,a⟩
  · refine ⟨2, ?_⟩
    have : (g.J : ℝˢ) ≤ (D.n : ℝˢ)^2 := by trop [g.fits, Fits.large D.S (n := D.n)]
    exact_mod_cast this

theorem pad (g : Gauge D) (h : Room D.S D.n) : Nonempty g.Pad := by
  let k := Module.finrank ℚ D.K
  let R := 2^k
  have hp : SmallPort (fixed (Fin R)) D.n := by
    have : hcard (fixed (Fin R)) = std R := by standardize; simp
    constructor <;> rw [this]
    · exact .std ⟨_,rfl⟩
    refine ⟨1, ?_⟩
    have : ((std R : ℕˢ) : ℝˢ) ≤ (D.n : ℝˢ)^1 := by
      rw [show ((std R : ℕˢ) : ℝˢ) = std (R:ℝ) from by standardize; rfl]
      trop [Fits.large D.S (n := D.n)]
    exact_mod_cast this
  obtain ⟨p,k⟩ := h.fresh (g.smallPort h) hp g.port
  exact ⟨⟨_, Nat.lt_two_pow_self, p,k.symm⟩⟩

namespace Pad
variable (p : g.Pad)

instance : NeZero p.R := ⟨by have := p.enough; omega⟩

def weave {R} [NeZero R] (j : Fin R) (J : ℕ) :
    Fin R × Fin J ≃ Fin (R*J) :=
  ((Equiv.swap j 0).prodCongr (.refl _)).trans finProdFinEquiv

def pair := hpPair p.port g.port p.orth

def big (j : Fin p.R) : Gauge D where
  theta := g.theta
  unit := g.unit
  arch := g.arch
  J := std p.R * g.J
  port := hpSub p.pair (hpFull ★[J := g.J](weave j J))
  fits := by
    have h : ((std p.R : ℕˢ) : ℝˢ) = std (p.R:ℝ) := by standardize; rfl
    push_cast
    trop [g.fits]

abbrev block := hpGet p.port

abbrev proj (j : Fin p.R) : D.R := Op.block p.block j

theorem inflate (j : Fin p.R) :
    p.proj j = Op.inflate p.port (Op.block (iid _) j) := by
  rw [Op.inflate_block,proj]
  congr 1; standardize; rfl

theorem proj_G (j r) : Commute (D.lift (p.proj j)) (g.G r) := by
  rw [p.inflate]
  exact funext fun σ => ((Op.pure_block ..).commute_inflate p.orth _).eq

theorem proj_B (j) : Commute (D.lift (p.proj j)) g.B := by
  rw [p.inflate]
  exact funext fun σ => ((Op.pure_block ..).commute_inflate p.orth _).eq

theorem proj_extra (j r) : Commute (D.lift (p.proj j)) (g.extra r) :=
  (p.proj_G j r).mul_right (p.proj_B j)

end Pad

end OAI.NumberTheory.ShaFiniteness.Gauge
