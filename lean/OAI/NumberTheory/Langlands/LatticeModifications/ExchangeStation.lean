module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

/-!
# Tolls at station limits

Slots at a valid station eventually admit the limit toll.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}

lemma FieldSetup.Scope.Quake.Legal.toll {q : l.Quake} (h : q.Legal) :
    q.Toll q.toll :=
  q.toll_spec (Open.toll h.orders)

lemma Venue.Limit.toll {Z : Finset ℕ} {v : I → Venue l y} {v0 : Venue l y} {z : ℕ}
    (lim : Venue.Limit U Z v v0) (hz : z ∈ Z) {c} (hq : (v0.quake z).Toll c) :
    ∀ᶠ i in U.f, ((v i).quake z).Toll c := by
  obtain ⟨d,hd⟩ := exists_gt c
  have h : ∀ᶠ i in U.f, TagSynch d ((v i).quake z).tag (v0.quake z).tag :=
    eventually_all.mpr fun j => lim z hz j d
  filter_upwards [h] with i hi
  exact hq.perturb rfl hd hi.symm

lemma Station.Valid.toll {r : Station I l y} {A : Badges} {z : ℕ}
    (valid : r.Valid U A) (hz : z ∈ A.slots) :
    ∀ᶠ i in U.f, ((r.v i).quake z).Toll (r.v0.quake z).toll :=
  valid.v.toll hz (valid.legal z hz).toll


end OAI.NumberTheory.Langlands.LatticeModifications
