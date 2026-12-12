module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameCriterion
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BasicEff
public import OAI.NumberTheory.Transcendence.Arith.Local.UnramAlgorithm

/-!
# Algorithmic conclusion from a test-search algorithm

This node uses the following algorithm `TestSearch`, to be discharged
via ACF: find a separating family of tests together with a threshold
for spreading to reduction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective Arith.Local

namespace Tame

namespace Signature

instance : ERep Signature where
  task s := getE s.count ∧ₑ getE s.dim ∧ₑ getE s.degree ∧ₑ getE s.weights

@[effect] theorem eff_mk : Eff mk := by
  eff_intro n d e w
  eff_change getE n ∧ₑ getE d ∧ₑ getE e ∧ₑ getE w
  eff

@[effect] theorem eff_count : Eff count := by
  eff_intro (s, h)
  eff_rep at h
  eff

@[effect] theorem eff_dim : Eff dim := by
  eff_intro (s, h)
  eff_rep at h
  eff

@[effect] theorem eff_degree : Eff degree := by
  eff_intro (s, h)
  eff_rep at h
  eff

@[effect] theorem eff_weights : Eff weights := by
  eff_intro (s, h)
  eff_rep at h
  eff

@[effect] theorem can_enum : Can (enumerate Signature) := by
  eff_enum fun s : Σ k, Σ d : Fin k → ℕ, (Fin k → ℕ) × (∀ i, Fin (d i) → ℤ) =>
    mk s.1 s.2.1 s.2.2.1 s.2.2.2
  · exact fun s => ⟨⟨s.count, s.dim, s.degree, s.weights⟩, rfl⟩
  · eff
  · eff

end Signature

variable {n : Type} [DecidableEq n] [Fintype n]

structure Cert (G : Model n) (μ : Cochar n qbar) (s : Signature)
    (r : s.Family n qbar) (b : ℕ) : Prop where
  sep : s.Separates (fun i => (r i).map (algebraMap qbar ℂ)) G (μ.base ℂ)
  spread (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
    b < p.val → CleanGL ι μ.2 → (∀ i, CleanTest ι (r i)) →
      s.Separates (fun i => reduceTest ι (r i)) G (μ.red p ι)

class TestSearch : Prop where
  algorithm : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n], finData n ⟶ₑ
    INPUT (G : Model n) (μ : Cochar n qbar),
    ALL (_ : G.IsGroup ℂ) (_ : ∀ t, (μ.base ℂ).hom t ∈ G.pts ℂ),
    FIND x : Σ s : Signature, s.Family n qbar × ℕ, Cert G μ x.1 x.2.1 x.2.2)

@[effect] theorem eff_twist : Eff twist := by unfold twist; eff
@[effect] theorem eff_precision : Eff precision := by unfold precision; eff
@[effect] theorem eff_lengthNeeded : Eff lengthNeeded := by unfold lengthNeeded; eff
@[effect] theorem eff_cost : Eff cost := by unfold cost; eff

open Filter in
private theorem eventually_enough (G : Model n) (μ : Cochar n qbar) (s : Signature) :
    ∀ᶠ D in atTop, Enough G μ s D := by
  have nat (k : ℕ) := eventually_ge_atTop k
  have int (k : ℤ) : ∀ᶠ d : ℕ in atTop, |k| ≤ (d : ℤ) := by
    simpa only [← Int.ofNat_le, Int.natCast_natAbs] using nat k.natAbs
  have eqns : ∀ᶠ D in atTop, ∀ P ∈ G.eqns, P.totalDegree ≤ D :=
    (eventually_all_finite G.eqns.finite_toSet).mpr fun _ _ => nat _
  filter_upwards [nat 1, eqns, eventually_all.mpr (fun i => nat (s.degree i)),
    nat (Fintype.card n), eventually_all.mpr (fun i => nat (s.dim i)),
    eventually_all.mpr (fun i => int (μ.1 i)),
    eventually_all.mpr (fun i => eventually_all.mpr fun j => int (s.weights i j))]
    with D h e d c m w w'
  exact ⟨h, e, d, c, m, w, w'⟩

mk_iff_of_inductive_prop OAI.NumberTheory.Transcendence.MumfordTate.J.Tame.Enough OAI.NumberTheory.Transcendence.MumfordTate.J.Tame.enough_iff

theorem find_enough :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n], finData n ⟶ₑ
      INPUT (G : Model n) (μ : Cochar n qbar) (s : Signature), FIND D, Enough G μ s D) := by
  eff_intro' n G μ s
  eff_search
  · exact (eventually_enough G μ s).exists
  · eff
  · eff_intro D
    rw [enough_iff]
    eff

theorem can_clean [UnramAlgorithm] :
    Can (ALL (I : Type) [ERep I], listAll I ⟶ₑ INPUT f : I → qbar,
      FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → ∀ (ι : qbar →+* Qpbar p) i, Clean ι (f i)) := by
  eff_intro I _ enum f
  eff_obtain l hl := enum
  eff_obtain b hb := UnramAlgorithm.coefficients (l.map f)
  · eff
  eff_use b
  · eff
  · exact fun p hp ι i => hb p hp ι _ (List.mem_map.mpr ⟨_, hl i, rfl⟩)

theorem can_cleanGL [UnramAlgorithm] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n], finData n ⟶ₑ
      INPUT x : GL n qbar, FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
        ∀ ι : qbar →+* Qpbar p, CleanGL ι x) := by
  eff_intro' n x
  eff_apply can_clean (Bool × n × n) (glEntries x) <;> eff

theorem can_cleanFamily [UnramAlgorithm] :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n], finData n ⟶ₑ
      INPUT (s : Signature) (r : s.Family n qbar),
      FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
        ∀ (ι : qbar →+* Qpbar p) i, CleanTest ι (r i)) := by
  eff_intro' n s r
  eff_obtain b hb := can_clean
    (Σ i, Word n (s.degree i) × Fin (s.dim i) × Fin (s.dim i))
    (fun x => (r x.1).1 x.2.1 x.2.2.1 x.2.2.2)
  · eff
  · eff
  eff_obtain d hd := can_clean
    (Σ i, Bool × Fin (s.dim i) × Fin (s.dim i))
    (fun x => glEntries (r x.1).2 x.2)
  · eff
  · eff
  eff_use max b d
  · eff
  · intro p hp ι i
    obtain ⟨hb', hd'⟩ := max_lt_iff.mp hp
    exact ⟨fun a k l => hb p hb' ι ⟨i, a, k, l⟩, fun j => hd p hd' ι ⟨i, j⟩⟩

end Tame

open Tame in
theorem TameAlgorithm.assemblyStep [TestSearch] [UnramAlgorithm] : TameAlgorithm where
  ht h := h.ht
  large := by
    eff_intro' K n X ρ G μ z c μ' setup good lift +getJet
    eff_obtain N (jet) := getJet
    eff_obtain x cert := TestSearch.algorithm n G μ setup.isGroup setup.μ_mem
    · eff
    · eff
    · eff
    eff_obtain D en := find_enough n G μ x.1
    · eff
    · eff
    · eff
    · eff
    eff_obtain bp hjet := jet eff_snd (lengthNeeded N D)
    · eff
    eff_obtain bu hu := UnramAlgorithm.inertia K
    · eff
    eff_obtain bz cz := can_cleanGL n z
    · eff
    · eff
    eff_obtain bm cm := can_cleanGL n μ.2
    · eff
    · eff
    eff_obtain bm' cm' := can_cleanGL (Fin c.m) μ'.2
    · eff
    · eff
    eff_obtain br cr := can_cleanFamily n x.1 x.2.1
    · eff
    · eff
    · eff
    eff_use max (cost N D) (max x.2.2 (max bp (max bu (max bz (max bm (max bm' br))))))
    · eff
    · intro p hp iso
      simp only [max_lt_iff] at hp
      obtain ⟨h, hx, hp, hu', hz, hm, hm', hr⟩ := hp
      exact criterion setup good lift iso x.2.1 cert.sep en h (hjet p hp) (hu p hu')
        (cz p hz) (cm p hm) (cm' p hm') (cr p hr)
        (fun ι => cert.spread p ι hx (cm p hm ι) (cr p hr ι))

end OAI.NumberTheory.Transcendence.MumfordTate.J
