module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Truncate
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation

/-!
# Arch-net and grids of tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Plinth Station

structure Kiosk {k : ℕ} (U : UFrame I) {N : Plinth r.v k} (A : Badges) (a : Badge)
    (G : N.Grille) (β : I → ℝ) (z : S.clock.Osc → ℝ) where
  fast : r.Fast U A k a
  net : r.Stucco U A k a N
  pass (i : I) : Fin (net.n i) → Index S → Pass N i
  lab (i j n) : (pass i j n).lab = net.label i j
  ray (i j n) (w : I → S.clock.Osc → ℝ) (R) :
    G.ray w i n R = (pass i j n).band (R • w i)
  rooted (i j n) : (pass i j n).rooted β z
  tier : ∃ m, ∀ᶠ i in U.f, ∀ j n, (pass i j n).Tier m

variable {k : ℕ} {A : Badges} {a : Badge}
  {N : Plinth r.v k} {G : N.Grille} {β : I → ℝ} {z : S.clock.Osc → ℝ}

lemma get_kiosk [HasStucco.{u} S] (ahead : ∀ q : l.Quake, q.Ahead) (v : r.Valid U A)
    (good : N.Good U (r.v0.tariff k)) (fast : r.Fast U A k a) (hp : ∀ᶠ i in U.f, 0 < β i)
    (hz : z ∈ N.cone) (root : G.Rooted U β z) :
    Nonempty (Kiosk U A a G β z) := by
  obtain ⟨s⟩ := HasStucco.exists_pack v.flight fast good
  obtain ⟨s, hs⟩ := truncate s (show ∀ᶠ _ in _, _ from root)
  choose g hg using fun i j n => (hs i j).2 n
  have clear := fun d hd => good.setBack.clear (fun h =>
    ((r.v0.quake k).tariff_of_ordinary h).le) (z := d) hd
  let m : ∀ i, Fin (s.n i) → Index S → Pass N i :=
    fun i j n => ⟨g i j n, _, clear _ (hs i j).1, s.label i j⟩
  have rt (i j n) : (m i j n).rooted β z := by
    intro x hx
    unfold Pass.band at hx
    rw [add_zero] at hx
    exact (hg i j n).2 hx
  refine ⟨fast, s, m, fun _ _ _ => rfl, ?_, rt, ?_⟩
  · intro i j n w R
    ext
    constructor
    · rintro ⟨g', hg', h⟩
      cases Option.mem_unique (hg i j n).1 hg'
      exact h
    · exact fun h => ⟨_, (hg i j n).1, h⟩
  · obtain ⟨p, ht⟩ := s.tier
    obtain ⟨q, hq⟩ := good.root
    refine ⟨max p q, ?_⟩
    filter_upwards [hp, ht, hq, v.toll fast.slot]
    rintro i bp tn ⟨w, hw, tw⟩ toll j n
    refine ⟨S.levels.subset (le_max_left _ _) (tn j), fun x hx => ?_⟩
    obtain ⟨w', hw', h⟩ := rt i j n hx
    cases Option.mem_unique hw hw'
    exact (ahead _).tether toll (clear _ (N.goodCone.smul_mem bp hz))
      h (tw.mono (le_max_right ..)).bound

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
