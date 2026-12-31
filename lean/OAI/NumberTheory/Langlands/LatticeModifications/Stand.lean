module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Gate

/-!
# Stands: a joint slot rectangle at one carrier location
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open FieldSetup MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}

abbrev FieldSetup.Pegboard (S : FieldSetup F) (Z : Finset ℕ) := Z × S.clock.Osc

@[ext]
structure Stand (v : I → Venue l y) (Z : Finset ℕ) where
  atSlot : ∀ k : Z, Plinth v k

namespace Stand

variable {Z Z' : Finset ℕ} {v : I → Venue l y} (B : Stand v Z)

def reindex (f : J → I) : Stand (v ∘ f) Z :=
  ⟨fun k => (B.atSlot k).reindex f⟩

def restrict (h : Z' ⊆ Z) : Stand v Z' :=
  ⟨fun k => B.atSlot ⟨k, h k.2⟩⟩

def area : ℝ := ∏ k : Z, (B.atSlot k).area

lemma area_nonneg : 0 ≤ B.area := Finset.prod_nonneg fun _ _ => Plinth.area_nonneg _

def cone : Set (S.Pegboard Z → ℝ) :=
  {d | ∀ k : Z, Function.curry d k ∈ (B.atSlot k).cone}

/-- String/marking part of the zone constraint.
Only active pose slots are tested; offset constraints are additional. -/
def zone (i : I) (d : S.Pegboard Z → ℝ) : Set ((v i).Pose Z') :=
  {P | ∀ k : Z, ∀ h : (k : ℕ) ∈ Z', P.pair ⟨k, h⟩ ∈ (B.atSlot k).zone i (Function.curry d k)}

lemma zone_anti (i) : Antitone (B.zone (Z' := Z') i) :=
  fun _ _ le _ hx k hk => (B.atSlot k).zone_anti i (fun _ => le _) (hx k hk)

end Stand

variable {Z : Finset ℕ} {v : I → Venue l y}

lemma Plinth.goodCone {k} (X : Plinth v k) : Crystal.GoodCone X.cone :=
  ⟨ClockData.isOpen_dropCone, ClockData.convex_dropCone, fun hz => (ClockData.mem_dropCone.mp hz).pos,
   fun ha hz => ClockData.smul_dropCone hz ha⟩

lemma Stand.goodCone (B : Stand v Z) : Crystal.GoodCone B.cone where
  isOpen := by
    rw [cone, Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro k
    apply (B.atSlot k).goodCone.isOpen.preimage (f := fun d => Function.curry d k)
    exact continuous_pi fun i => continuous_apply _
  convex := by
    intro _ hz _ hz' _ _ ha hb h k
    exact (B.atSlot k).goodCone.convex (hz k) (hz' k) ha hb h
  pos hz i := (B.atSlot i.1).goodCone.pos (hz _) i.2
  smul_mem ha hz k := (B.atSlot k).goodCone.smul_mem ha (hz k)

namespace Plinth

variable {k} (X : Plinth v k)

def stand : Stand v {k} where
  atSlot j := cast (congrArg (Plinth v) (Finset.mem_singleton.mp j.2).symm) X

@[simp] lemma stand_atSlot :
    X.stand.atSlot ⟨k, Finset.mem_singleton_self _⟩ = X := rfl

@[simp] lemma stand_area : X.stand.area = X.area := by
  rw [Stand.area, Fintype.prod_unique]
  exact rfl

@[simp] lemma stand_mem_cone (d) :
    d ∈ X.stand.cone ↔ Function.curry d ⟨k, by simp⟩ ∈ X.cone :=
  ⟨fun h => h ⟨k, Finset.mem_singleton_self k⟩, by
    intro h j
    rw [show j = ⟨k, by simp⟩ from Subsingleton.elim ..]
    exact h⟩

lemma stand_mem_zone (i d) (P : (v i).Pose Z) (hk : k ∈ Z) :
    P ∈ X.stand.zone i d ↔ P.pair ⟨k, hk⟩ ∈ X.zone i (Function.curry d ⟨k, by simp⟩) :=
  ⟨fun h => h ⟨k, Finset.mem_singleton_self k⟩ hk, by
    intro h j
    rw [show j = ⟨k, by simp⟩ from Subsingleton.elim ..]
    exact fun _ => h⟩

end Plinth

end OAI.NumberTheory.Langlands.LatticeModifications
