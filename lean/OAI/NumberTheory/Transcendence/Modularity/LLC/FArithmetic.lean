module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatDefinite
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GSplit

/-! # Arithmetic structure of a stabilizer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Nat (Primes)

/-- Γ is the group of rational units which are units at q,
for some definite quaternion algebra ramified at q and infinity. -/
structure Arithmetic {q : Primes} (Γ : Subgroup (GLAd.Away {q})) where
  D : Definite {q}
  mem (g) : g ∈ Γ ↔ ∃ d : D.Aˣ, D.away d = g ∧ D.ramU q (by simp) d ∈ Dq.U q

namespace Arithmetic

variable {q : Primes} {Γ : Subgroup (GLAd.Away {q})} (A : Arithmetic Γ)

private theorem exists_unit (g : Γ) :
    ∃ d : A.D.Aˣ, A.D.away d = g.1 ∧ A.D.ramU q (by simp) d ∈ Dq.U q :=
  (A.mem _).mp g.2

@[no_expose] def unit : Γ →* A.D.Aˣ where
  toFun g := (A.exists_unit g).choose
  map_one' := A.D.away_injective (by rw [(A.exists_unit _).choose_spec.1, map_one]; rfl)
  map_mul' g h := A.D.away_injective (by
    rw [map_mul,
    (A.exists_unit _).choose_spec.1, (A.exists_unit _).choose_spec.1,
    (A.exists_unit _).choose_spec.1]; rfl)

lemma away_unit (g : Γ) : A.D.away (A.unit g) = g.1 :=
  (A.exists_unit g).choose_spec.1

def ram : Γ →* Dq q := (A.D.ramU q (by simp)).comp A.unit

lemma ram_mem (g : Γ) : A.ram g ∈ Dq.U q := (A.exists_unit g).choose_spec.2

def filtration (n : ℕ) : Subgroup Γ := (Dq.filtration q n).comap A.ram

lemma eq_unit (d : A.D.Aˣ) (hd : A.D.ramU q (by simp) d ∈ Dq.U q) :
    ∃ g, A.unit g = d :=
  ⟨⟨_,(A.mem _).mpr ⟨d,rfl,hd⟩⟩, A.D.away_injective (A.away_unit _)⟩

end Arithmetic

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
