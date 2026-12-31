module

public import OAI.NumberTheory.Langlands.RingModel
public import OAI.ArithmeticGeometry.Langlands.UnramifiedConstants

/-!
# Period-ring facts

API packaging the key period-ring properties used in downstream theories:

* the elementary structure from `PeriodRingModel`;
* injectivity of the ring maps;
* smooth constants (including a fraction-field assertion);
* the fundamental sequence, and surjectivity of `φ - 1`;
* an orbit-continuity property.

This is a global data class alongside `PeriodRings`. The actual construction
depends in particular on Tate's H⁰ calculation and FF annulus theory.

Further APIs, e.g. the realization as FF periods, are separate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Topology

variable [PeriodRings]

/-- Period ring properties; see file documentation. -/
class PeriodRingFacts extends PeriodRingModel where
  st_injective (p : ℕ) [Fact p.Prime] : Function.Injective (algebraMap (BSt p) (BdR p))
  /-- Unramified constants. -/
  unram (p : ℕ) [Fact p.Prime] : periodUnram p →ₐ[ℚ_[p]] BCris p
  map_unram {p : ℕ} [Fact p.Prime] (x : periodUnram p) :
    algebraMap _ (BdR p) (unram p x) = algebraMap (QpBar p) (BdR p) x
  phi_root {p : ℕ} [Fact p.Prime] (x : periodUnram p) {n : ℕ} (hn : p.Coprime n) (hx : x ^ n = 1) :
    BCris.phi p (unram p x) = unram p (x ^ p)
  smooth {p : ℕ} [Fact p.Prime] (x : BdR p) :
    (∀ᶠ g : Gp p in 𝓝 1, g • x = x) → ∃ a : QpBar p, algebraMap _ _ a = x
  unram_of_fraction {p : ℕ} [Fact p.Prime] (x : QpBar p) (a b : BSt p) (hb : b ≠ 0)
      (h : algebraMap _ (BdR p) x * algebraMap _ _ b = algebraMap _ _ a) :
    x ∈ periodUnram p
  fundamental {p : ℕ} [Fact p.Prime] (x : BdR p) :
    ∃ y : BCris p, BCris.phi p y = y ∧
      x - algebraMap _ _ y ∈ (algebraMap (BdRPlus p) _).range
  constants {p : ℕ} [Fact p.Prime] (x : BCris p) (hφ : BCris.phi p x = x)
      (h : algebraMap _ (BdR p) x ∈ (algebraMap (BdRPlus p) _).range) :
    ∃ a : ℚ_[p], algebraMap _ _ a = x
  phi_sub {p : ℕ} [Fact p.Prime] (x : BCris p) : ∃ y, BCris.phi p y - y = x
  orbit (p : ℕ) [Fact p.Prime] : ∃ L : BdR p →ₗ[ℚ_[p]] ℚ_[p], L 1 = 1 ∧
    ∀ a b : BdR p, Continuous (fun g : Gp p => L (a * (g • b)))

namespace BdR
export PeriodRingFacts (smooth fundamental orbit)
end BdR

namespace BCris
export PeriodRingFacts (unram map_unram phi_root constants phi_sub)
end BCris

namespace BSt
export PeriodRingFacts (unram_of_fraction)
end BSt

variable [PeriodRingFacts] (p : ℕ) [Fact p.Prime]

theorem BSt.injective : Function.Injective (algebraMap (BSt p) (BdR p)) :=
  PeriodRingFacts.st_injective p

instance : IsDomain (BSt p) := Function.Injective.isDomain _ (BSt.injective p)

theorem BCris.injective : Function.Injective (algebraMap (BCris p) (BdR p)) := by
  rw [IsScalarTower.algebraMap_eq _ (BSt p) _]
  exact (BSt.injective p).comp (BSt.cris_injective p)

instance : IsDomain (BCris p) := Function.Injective.isDomain _ (BCris.injective p)

/-- Unramified constants in `BSt`. -/
def BSt.unram : periodUnram p →ₐ[ℚ_[p]] BSt p :=
  (IsScalarTower.toAlgHom ..).comp (BCris.unram p)

variable {p}

namespace BCris

theorem smul_t (g : Gp p) : g • t p = cycloQ _ p g • t p := by
  apply injective p
  rw [← BdR.smul_cris, map_t, BdR.smul_t, ← map_t]
  exact (map_smul (IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BdR p)) _ _).symm

theorem smul_unram (g : Gp p) (x : periodUnram p) :
    g • unram p x = unram p (periodUnram.restrict g x) := by
  apply injective p
  rw [← BdR.smul_cris, map_unram, map_unram, periodUnram.coe_restrict, BdR.smul_bar]
  rfl

theorem phi_unram {g : Gp p} (hg : periodUnram.IsFrob g) (x : periodUnram p) :
    phi p (unram p x) = g • unram p x := by
  rw [smul_unram]
  have : (phi p).toAlgHom.comp (unram p) =
      (unram p).comp (periodUnram.restrict g).toAlgHom := by
    apply periodUnram.hom_ext
    intro y n hn hy
    have hy' : (y : QpBar p) ^ n = 1 := congrArg Subtype.val hy
    have : periodUnram.restrict g y = y ^ p := Subtype.ext (by
      rw [periodUnram.coe_restrict, hg _ n hn hy']
      rfl)
    change phi p (unram p y) = unram p (periodUnram.restrict g y)
    rw [phi_root _ hn hy, this]
  exact DFunLike.congr_fun this x

theorem unram_of_fraction (x : QpBar p) (a b : BCris p) (hb : b ≠ 0)
    (h : algebraMap _ (BdR p) x * algebraMap _ _ b = algebraMap _ _ a) :
    x ∈ periodUnram p := by
  apply BSt.unram_of_fraction x (algebraMap _ _ a) (algebraMap _ _ b)
  · exact (map_ne_zero_iff _ (BSt.cris_injective p)).mpr hb
  · rwa [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end BCris

namespace BSt

theorem smul_t (g : Gp p) : g • t p = cycloQ _ p g • t p := by
  rw [t, smul_cris, BCris.smul_t]
  exact map_smul (IsScalarTower.toAlgHom ℚ_[p] (BCris p) (BSt p)) _ _

theorem cris_unram (x : periodUnram p) :
    algebraMap _ (BSt p) (BCris.unram p x) = unram p x := rfl

theorem map_unram (x : periodUnram p) :
    algebraMap _ (BdR p) (unram p x) = algebraMap (QpBar p) (BdR p) x := by
  rw [← cris_unram, ← IsScalarTower.algebraMap_apply, BCris.map_unram]

theorem smul_unram (g : Gp p) (x : periodUnram p) :
    g • unram p x = unram p (periodUnram.restrict g x) := by
  rw [← cris_unram, smul_cris, BCris.smul_unram, cris_unram]

theorem phi_unram {g : Gp p} (hg : periodUnram.IsFrob g) (x : periodUnram p) :
    phi p (unram p x) = g • unram p x := by
  rw [← cris_unram, phi_cris, BCris.phi_unram hg, smul_cris]

theorem N_unram (x : periodUnram p) : N p (unram p x) = 0 :=
  N_cris _

end BSt

theorem BCris.smooth (x : BCris p) (hx : ∀ᶠ g : Gp p in 𝓝 1, g • x = x) :
    ∃ a, unram p a = x := by
  obtain ⟨a, ha⟩ := BdR.smooth (algebraMap _ _ x) (hx.mono fun g e => by rw [BdR.smul_cris, e])
  have hm := unram_of_fraction a x 1 one_ne_zero (by rw [map_one, mul_one, ha])
  exact ⟨⟨a, hm⟩, injective p (by rw [map_unram]; exact ha)⟩

theorem BSt.smooth (x : BSt p) (hx : ∀ᶠ g : Gp p in 𝓝 1, g • x = x) :
    ∃ a, unram p a = x := by
  obtain ⟨a, ha⟩ := BdR.smooth (algebraMap _ _ x) (hx.mono fun g e => by rw [BdR.smul_st, e])
  have hm := unram_of_fraction a x 1 one_ne_zero (by rw [map_one, mul_one, ha])
  exact ⟨⟨a, hm⟩, injective p (by rw [map_unram]; exact ha)⟩

end OAI.NumberTheory.Langlands
