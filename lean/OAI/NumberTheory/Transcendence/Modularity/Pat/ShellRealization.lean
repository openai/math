module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Panel
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest

/-!
# Global realization of panel multiplicities

Assembly node for the Mazur argument.

Simultaneous realization: starting with an all-basic panel spherical at q,
we want an integral global test whose restriction to Iwahori-level subgroup
also realizes the panel with q-probe changed to Iwahori.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

namespace Test
variable {R : Type} [CommRing R]

variable (t : Test R GLAd) (q : Primes)

/-- Restrict an adelic test to Iwahori-level subgroup. -/
abbrev iwRestrict : Test R GLAd where
  H := t.H ⊓ (GLq.I q).comap (Modularity.R.eval GLq.K q)
  co := t.co.of_le
    (t.co.isOpen.inter ((GLq.co_I q).isOpen.preimage (Modularity.R.continuous_eval GLq.K q))) inf_le_left
  n := t.n
  ρ := t.ρ.comp (Subgroup.inclusion inf_le_left)
  lc := t.lc.comp_continuous (continuous_subtype_val.subtype_mk _)

lemma iwRestrict_le : (t.iwRestrict q).H ≤ t.H := inf_le_left

lemma iwRestrict_mem (x) :
    x ∈ (t.iwRestrict q).H ↔ x ∈ t.H ∧ x q ∈ GLq.I q := by
  rw [← Modularity.R.eval_apply]
  rfl

lemma iwRestrict_ρ (x : (t.iwRestrict q).H) :
    (t.iwRestrict q).ρ x = t.ρ ⟨x.val, x.prop.1⟩ := rfl

lemma map_iwRestrict {S : Type} [CommRing S] (f : R →+* S) :
    (t.iwRestrict q).map f = (t.map f).iwRestrict q := rfl

lemma iwRestrict_mem_ker (x) :
    x ∈ (t.iwRestrict q).ker ↔ x ∈ t.ker ∧ x q ∈ GLq.I q := by
  rw [mem_ker, mem_ker, ← Modularity.R.eval_apply]
  exact ⟨fun ⟨hx, e⟩ => ⟨⟨hx.1, e⟩, hx.2⟩, fun ⟨⟨hx, e⟩, h⟩ => ⟨⟨hx, h⟩, e⟩⟩

end Test

namespace Pat

class Realization : Prop where
  realize {P : Panel} {p q : Primes} (ne : q ≠ p)
    (h : P.Good p) (b : P.Basic) (s : P q = .sph) :
    ∃ t : Test (OBar p) GLAd,
      t.H ≤ GLAd.Kp (p.val ^ 2) ∧
      (∀ g ∈ GLq.K q, GLAd.single q g ∈ t.ker) ∧
      (∀ e : Entry, P.mult p e = (t.map (oToC p)).mult e.gl) ∧
      (∀ e : Entry,
        (P.set q .iw).mult p e = ((t.iwRestrict q).map (oToC p)).mult e.gl)

end Pat
end OAI.NumberTheory.Transcendence.Modularity
