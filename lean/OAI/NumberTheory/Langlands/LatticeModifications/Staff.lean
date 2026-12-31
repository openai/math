module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fast
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier

/-!
# Eligibility and job sites
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open FieldSetup MGL Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}
  {v : I → Venue l y} {k : ℕ} {Z : Finset ℕ}

namespace Plinth

variable (X : Plinth v k)

structure Good (U : UFrame I) (cost : ℝ) : Prop where
  setBack : X.SetBack cost
  root : ∃ n, ∀ᶠ i in U.f, ∃ w ∈ X.root i, w.center.Tier n

lemma Good.weaken {X : Plinth v k} {U : UFrame I} {c c' : ℝ}
    (h : X.Good U c) (hc : c' ≤ c) : X.Good U c' :=
  ⟨setBack_mono h.setBack hc, h.root⟩

lemma Good.reindex {X : Plinth v k} {U : UFrame I} {V : UFrame J} {c : ℝ}
    (h : X.Good U c) (g : V.Reindex U) : (X.reindex g).Good V c :=
  ⟨h.setBack, h.root.imp fun _ he => g.tendsto.eventually he⟩

lemma SetBack.clear {X : Plinth v k} {c} (h : X.SetBack c)
    (h' : (y k).Ordinary → c ≤ 0)
    {z} (hz : z ∈ X.cone) :
    (y k).Clear X.reading p c (X.base + z) := by
  rcases h with ⟨ho, he⟩ | h
  · rw [he, zero_add]
    exact (ClockData.mem_dropCone.mp hz).mono_margin (h' ho)
  · exact h.add_dir hz

variable (r : Station I l y) (A : Badges) (X : Plinth r.v k)

/-- Slot present and fastest wave heads in a direction eligible for this reading. -/
def Staffed (U : UFrame I) :=
  ∃ f, r.Fast U A k f ∧ (y k).Accepts X.reading (r.s0.side f.col)

/-- One-slot job sites. Typically `A.slots={k}` and β is the price width or a
fixed multiple. -/
def jobs (β : I → ℝ) (z : S.clock.Osc → ℝ) :
    Set (Σ i, r.poses A i) :=
  { P | P.2.Inside r.x (r.micro P.1) A ∧
    ∃ hk : k ∈ A.slots, P.2.pair ⟨k, hk⟩ ∈ X.zone P.1 (β P.1 • z) }

lemma jobs_anti {β : I → ℝ} (h : ∀ i, 0 ≤ β i) :
    Antitone (X.jobs r A β) := by
  rintro z z' hz P ⟨hi, hk, hP⟩
  exact ⟨hi, hk, X.zone_anti _ (smul_le_smul_of_nonneg_left hz (h _)) hP⟩

end Plinth

namespace Stand

def Good (B : Stand v Z) (U : UFrame I) (cost : ℕ → ℝ) :=
  ∀ j, (B.atSlot j).Good U (cost j)

variable (r : Station I l y) (A : Badges) (B : Stand r.v Z)

def Staffed (U : UFrame I) :=
  A.slots = Z ∧ ∀ j, (B.atSlot j).Staffed r A U

/-- Joint jobs; geometry ignores missing slots. -/
def jobs (β : I → ℝ) (z : S.Pegboard Z → ℝ) :
    Set (Σ i, r.poses A i) :=
  { P | P.2.Inside r.x (r.micro P.1) A ∧
    P.2 ∈ B.zone P.1 (β P.1 • z) }

lemma jobs_anti {β : I → ℝ} (h : ∀ i, 0 ≤ β i) :
    Antitone (B.jobs r A β) := by
  rintro z z' hz P ⟨hi, hP⟩
  exact ⟨hi, B.zone_anti _ (smul_le_smul_of_nonneg_left hz (h _)) hP⟩

end Stand

lemma Plinth.stand_jobs (r : Station I l y) (A : Badges) (X : Plinth r.v k)
    (hk : k ∈ A.slots) (β z) :
    X.stand.jobs r A β z = X.jobs r A β (Function.curry z ⟨k, by simp⟩) := by
  ext P
  simp only [Stand.jobs, Plinth.jobs, Set.mem_ofPred_eq, X.stand_mem_zone _ _ _ hk]
  exact and_congr_right (fun _ => ⟨fun hp => ⟨hk, hp⟩, fun ⟨_, hp⟩ => hp⟩)

end OAI.NumberTheory.Langlands.LatticeModifications
