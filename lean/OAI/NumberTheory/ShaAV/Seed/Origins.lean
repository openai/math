module

public import OAI.NumberTheory.ShaAV.Seed.Extract
public import OAI.NumberTheory.ShaAV.Seed.Prelim
public import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Interface
public import OAI.NumberTheory.ShaAV.Twist.Grid

/-!
# Origin fields and division fields
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness

variable [Pads] [TorusKit] {X : AV} {F : Amb} [NumberField F]

theorem divide (d : X.Defined F) (S : Finset Nat.Primes)
    (hs : Safe X S) (hi : ∀ q ∉ S, (X.auto d).InertiaGood q) :
    ∀ᶠ u in largeV X.g, ∀ p ∉ S, CanDivide d S u p := by
  filter_upwards [ParamV.eventually_dim, eventually_small_primes X.g S] with u hd hs'
  intro p hp K nK hK hb b hr
  obtain ⟨b', rfl⟩ := X.nsmul_surjective _ u.D_pos b
  obtain ⟨L, nL, hL, deg, hr', cheap⟩ := X.exists_division_field d hK u.D_pos hr
  exact ⟨L, nL, b', hL, after_division hb hs' hp hL deg
    (by rw [← hd]; exact log_division u)
    (fun q hq e => (cheap q (hi q hq) ((hs q hq).2 u) e).le), hr', rfl⟩

variable [X.Algebraic] [X.Standard] [X.Simple] [Auxiliary.Theory]

theorem origins (d : X.Defined F) (S : Finset Nat.Primes)
    (hs : Safe X S) (hi : ∀ q ∉ S, (X.auto d).InertiaGood q) :
    ∀ᶠ u in largeV X.g, Origins d S u := by
  obtain ⟨C, -, aux⟩ := Auxiliary.Theory.origin X F d S
  filter_upwards [ParamV.eventually_dim, eventually_small_primes X.g S,
    eventual_real X.g C] with u hd hs' hc
  intro p M T h
  obtain ⟨a, K, nK, hK, defn, rat, ht, -, cost, unram, exc⟩ :=
    aux M T h.killed p (hc.trans (Nat.cast_le.mpr (p_large h.low))) h.ple
  obtain ⟨L, nL, hL, deg, grid, cheap⟩ := X.exists_grid_field d hK u.D_pos
  have bud := start hs' h.clean unram (cost.trans (h.money hc))
    (fun q hq e => (exc q hq e).trans hc) hL deg
    (by rw [← hd]; exact log_grid u)
    (fun q hq e => (cheap q (hi q hq) ((hs q hq).2 u) e).le)
  exact ⟨L, nL, a, hK.trans hL, grid, defn.mono hL, rat,
    h.height (ht.trans (h.money hc)), bud⟩

end SAV.Approx
