module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG

variable {R : Roster} {S : Shape R}


open Space Shape

variable {A C : R.Alg}

abbrev Roster.arrow (R : Roster) (B : Set R.I) : Roster :=
  {R with I := B, slots := Fintype.ofFinite _, decSlots := inferInstance}

abbrev Shape.arrow (S : Shape R) (B : Set R.I) : Shape (R.arrow B) :=
  ⟨fun i => S.profile i.1, fun i => S.neutral i.1⟩

def Roster.aim (R : Roster) (B : Set R.I) : R.JAll →* (R.arrow B).JAll where
  toFun j i := j i.1
  map_one' := rfl
  map_mul' _ _ := rfl

open Classical in
def Roster.fire (R : Roster) (B : Set R.I) (j : (R.arrow B).JAll) : R.JAll :=
  fun i => if h : i ∈ B then j ⟨i,h⟩ else 1

lemma Roster.aim_fire (B : Set R.I) (j) : R.aim B (R.fire B j) = j := by
  ext1 i
  exact dite_eq_left i.2

lemma Roster.continuous_fire (B : Set R.I) : Continuous (R.fire B) := by
  classical
  refine continuous_pi fun i => ?_
  unfold fire
  by_cases hi : i ∈ B
  · simp only [dite_eq_left hi]
    exact continuous_apply _
  · simp only [dite_eq_right hi]
    exact continuous_const

namespace Shape

def aim (S : Shape R) (B : Set R.I) (l : ℕ∞) :
    S.atlas l ⟶ (S.arrow B).atlas l where
  app x i := x i.1
  naturality _ _ := rfl

variable {l : ℕ∞} (B : Set R.I)
def Actor.aim (a : S.Actor l A) : (S.arrow B).Actor l A := fun i => a i.1

lemma Actor.Fits.aim {a : S.Actor l A} (h : a.Fits 0) : (a.aim B).Fits 0 :=
  fun i => h i.1

def aimMap (S : Shape R) (B : Set R.I) (l : ℕ∞) :
    (S.gd l).Map ((S.arrow B).gd l) (S.aim B l) where
  arr :=
    { app v := ⟨(S.aim B _).app v.src,_,v.fits.aim B⟩
      naturality _ _ := rfl }
  src := by intros; rfl
  tgt := by intros; rfl
  comp := by intros; rfl

end Shape

namespace Inspector

variable (B : Set R.I)
def aim (x : Inspector S A) : Inspector (S.arrow B) A where
  x := (S.aim B ⊤).app x.x
  marker φ i h := x.marker φ i.1 h
  mark φ i h := x.mark φ i.1 h
  natural _ _ _ e _ _ _ := x.natural _ _ _ e _ _ _

lemma aim_map (φ : A ⟶ C) (x : Inspector S A) :
    (x.map φ).aim B = Inspector.map (R := R.arrow B) φ (x.aim B) := rfl

lemma aim_smul (x : Inspector S A) (j : R.JAll) :
    (j • x).aim B = Inspector.shift (R := R.arrow B) (R.aim B j) (x.aim B) := rfl

lemma aim_act {a : S.Actor ⊤ A} (h : a.Fits 0) (x : Inspector S A) :
    (h.actInspector x).aim B = (h.aim B).actInspector (x.aim B) := rfl

lemma splice (x : Inspector S A) (y : Inspector (S.arrow B) A)
    (e : (S.aim B ⊤).app x.x = y.x) :
    ∃ z : Inspector S A, z.x = x.x ∧ z.aim B = y := by
  classical
  cases y with
  | mk y m h k =>
    cases e
    let z : Inspector S A :=
      { x := x.x
        marker := fun φ i p =>
          if hi : i ∈ B then m φ ⟨i,hi⟩ p else x.marker φ i p
        mark := by
          intro C _ φ i p
          split
          · exact h φ _ _
          · exact x.mark ..
        natural := by
          intro C E _ _ φ g ψ e i p q
          split
          · exact k _ _ _ e _ _ _
          · exact x.natural _ _ _ e _ _ _ }
    refine ⟨z, rfl, Inspector.ext rfl (fun _ i _ _ => ?_)⟩
    exact dite_eq_left i.2

end Inspector
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
