module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas

/-!
# Action at ends of edges

For each matrix frame slot, record the actor's gauge there, in a way
independent of level. These will also be used for bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open CategoryTheory AG Profile

variable {R : Roster} (S : Shape R)

structure Lead (n : ℕ) (E : Type) where
  act {l A} : S.Actor l A →* Gauge n E (R.Jet l A)
  map {l A B} (φ : A ⟶ B) (g : S.Actor l A) :
    Gauge.map (R.jetMap l φ) (act g) = act (Actor.map φ g)
  lower {l m A} (h : m ≤ l) (g : S.Actor l A) :
    Gauge.map (JetRing.lower h) (act g) = act (Actor.lower h g)

instance {n E} : One (S.Lead n E) where
  one := ⟨1, fun _ _ => map_one _, fun _ _ => map_one _⟩

variable (i : R.I)

/-- The last slot. -/
def endLead : S.Lead R.n R.E where
  act :=
    { toFun := fun a => (a i).2
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  map _ _ := rfl
  lower _ _ := rfl

/-- The twisted initial gauge. -/
def startLead : S.Lead R.n R.E where
  act := (twist ..).comp (S.endLead i).act
  map φ _ := twist_intertwine _ _ (R.map_twist _ φ) _
  lower h _ := twist_intertwine _ _ (R.lower_twist h) _

/-- At the head/source of a panel. -/
def srcLead (j : (S.profile i).Panel) :
    S.Lead ((S.profile i).size j) ((S.profile i).Factors j) where
  act :=
    { toFun := fun a => ((a i).1 j).1
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  map _ _ := rfl
  lower _ _ := rfl

def dstLead (j : (S.profile i).Panel) :
    S.Lead ((S.profile i).size j) ((S.profile i).Factors j) where
  act :=
    { toFun := fun a => ((a i).1 j).2
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  map _ _ := rfl
  lower _ _ := rfl

def vertexLead : (S.profile i).Vertex → S.Lead R.n R.E :=
  Fin.cases (S.startLead i) (fun j => S.dstLead i (.inl j))

def prevLead : (j : (S.profile i).Panel) →
    S.Lead ((S.profile i).size j) ((S.profile i).Factors j)
  | .inl j => S.vertexLead i j.castSucc
  | .inr _ => 1

variable {l : ℕ∞} {A : R.Alg} {a : S.Actor l A} {q : S.inputs A}

lemma vertexLead_act (v : (S.profile i).Vertex) (h : a.Fits q) :
    (S.vertexLead i v).act a =
      Actors.left (twist ..) v (Changes.Fit.actor h i) := by
  cases v using Fin.cases <;> rfl

lemma prevLead_act (j : (S.profile i).Panel) (h : a.Fits q) :
    (S.prevLead i j).act a =
      Actors.prev (twist ..) j (Changes.Fit.actor h i) := by
  cases j
  · exact vertexLead_act ..
  · rfl

lemma pass_before (j : (S.profile i).Panel) (h : a.Fits q) (x : S.atlas l A) :
    (S.prevLead i j).act a * (x i).before j =
      (h.act x i).before j * (S.srcLead i j).act a := by
  rw [← mul_inv_eq_iff_eq_mul, S.prevLead_act i j h]
  exact (Actors.before_act (twist ..) (Changes.Fit.actor h i) (x i) j).symm

lemma pass_last (h : a.Fits q) (x : S.atlas l A) :
    (S.vertexLead i (Fin.last _)).act a * (x i).last =
      (h.act x i).last * (S.endLead i).act a := by
  rw [← mul_inv_eq_iff_eq_mul, S.vertexLead_act i _ h]
  exact (Actors.last_act (twist ..) (Changes.Fit.actor h i) (x i)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
