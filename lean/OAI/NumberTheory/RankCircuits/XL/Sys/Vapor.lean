module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Sparks
public import OAI.NumberTheory.RankCircuits.XL.Sys.Sea
public import OAI.NumberTheory.RankCircuits.XL.Sys.Clapper
public import OAI.NumberTheory.RankCircuits.XL.Auto.GermAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Analytic

variable {p : Primes}

lemma vapor_torsion (s : Sect (V p)) : ∃ k : ℕ, (p.val ^ k : ℕ) • s = 0 := by
  obtain ⟨N,hN,f⟩ := exists_fixed_full s
  have : NeZero N := ⟨hN⟩
  have vanish (g : GA) : ∀ᶠ k : ℕ in atTop, (p.val ^ k : ℕ) • s g = 0 := by
    obtain ⟨k,h⟩ := V.torsion (s g)
    filter_upwards [eventually_ge_atTop k] with i hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [pow_add, mul_comm, mul_smul, h, smul_zero]
  obtain ⟨k,h⟩ := (eventually_all.mpr fun i => vanish (ig (compRep N i))).exists
  refine ⟨k,(cover_comp N).ext (f.smul _) Fixed.zero ?_⟩
  exact h

namespace Bay

variable (b : Bay p)

abbrev vapor : b.H →ₗ[ℤ_[p]] Sect (V p) :=
  SymH.bridge p b.seed.trFr Loop

variable [Chebot] [Germs] [Sparks]

lemma vapor_bridge : SymH.IsBridge p b.seed.trFr Loop b.vapor :=
  Germs.bridge b.diagnostic (Sparks.law p)

lemma vapor_at {x : b.H} {N : ℕ} (hN : 3 ≤ N) (h : Fixed (Level.full N) x) (k : KA) :
    At N (b.vapor x (ig k)) :=
  Sparks.stage hN (b.vapor_bridge.loops x _) (Germs.symbol_par ((x.fixed_val _).mpr h) k)

lemma vapor_eq :
    ∃ s : Seawater p b.seed.trFr,
      letI := s.action
      ∀ (g : GQ) (x : b.H), b.vapor (g • x) = g • b.vapor x := by
  let : DistribMulAction GQ b.H :=
    DistribMulAction.compHom _ (SymH.transport p b.seed.trFr Loop GQ)
  have eq (g : GQ) (x : b.H) : b.vapor (g • x) = g • b.vapor x :=
    SymH.bridge_transport b.vapor_bridge g x
  refine ⟨{
    linear := ⟨fun g _ _ => (SymH.transport p b.seed.trFr Loop GQ g).map_smul ..⟩
    adelic := ⟨fun _ _ _ => SymH.transport_shift ..⟩
    smooth := ?_ },eq⟩
  intro x g
  have lim : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by simpa using (continuous_id.tendsto g).const_mul g⁻¹
  filter_upwards [lim.eventually (sect_smooth (b.vapor x))] with h hh
  exact b.vapor_bridge.injective (by rw [eq, eq, ← inv_smul_eq_iff, ← mul_smul]; exact hh)
