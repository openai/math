module
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Hinge
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Carries.Porthole

/-! # Working with bare eye germs before forming the Yard -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT Shuttle _root_.CategoryTheory Filter
open scoped Ac

variable {I : Type} {M : Machine I} {a b : Grain M.N}

/-- Eye agreement of raw shoots. -/
def Glint (U : UFrame I) (v : Viewer M) (f g : Shoot M a b) : Prop :=
  ∀ᶠ i in U.f, (v.lamp i).eye.map (f.val i).arr = (v.lamp i).eye.map (g.val i).arr

variable {U : UFrame I} {v : Viewer M}

lemma Glint.of_same {f g : Shoot M a b} (h : f.Same U g) :
    Glint U v f g := h.mono fun _ e => congrArg _ (congrArg _ e)

lemma Glint.trans {f g k : Shoot M a b}
    (h : Glint U v f g) (l : Glint U v g k) : Glint U v f k :=
  (h.and l).mono fun _ s => s.1.trans s.2

lemma Glint.symm {f g : Shoot M a b} (h : Glint U v f g) : Glint U v g f :=
  h.mono fun _ s => s.symm

variable {r : Region M} {p : Grain M.N → Prop}

/-- Raw representative for a Yard arrow. -/
def Gleam {x y : Yard U v r p} (f : Shoot M x.grain y.grain) (u : x ⟶ y) :=
  ∀ᶠ i in U.f, (v.lamp i).eye.Carries (f.val i) (Yard.year u i)
namespace Gleam

lemma caught {H : Hedge M} (x y : Yard H.st.U v H.region p)
    (f : H.Arrow x.grain y.grain) : Gleam f.shoot (catchEdge x y f) := by
  apply (yearCatch (a := x) (b := y) f).mono
  intro i e
  rw [e]
  rfl

variable {x y z : Yard U v r p}

lemma id (x : Yard U v r p) : Gleam (.id _ _) (𝟙 x) := by
  apply (Yard.year_id x).mono
  intro i e
  rw [e]
  exact .id ..

lemma zero (x y : Yard U v r p) : Gleam 0 (0 : x ⟶ y) := by
  apply (Yard.year_zero x y).mono
  intro i e
  rw [e]
  exact (v.lamp i).eye.map_zero _ _

lemma glint {u : x ⟶ y} {f g}
    (h : Gleam f u) (k : Gleam g u) : Glint U v f g :=
  (h.and k).mono fun _ s => Eq.trans s.1 (Eq.symm s.2)

lemma add {u u' : x ⟶ y} {f g}
    (h : Gleam f u) (k : Gleam g u') : Gleam (f + g) (u + u') := by
  unfold Gleam
  filter_upwards [Yard.year_add u u', h, k] with i e a b
  rw [e]
  exact ((v.lamp i).eye.map_add _ _).trans (congrArg₂ (· + ·) a b)

lemma seq {u : x ⟶ y} {u' : y ⟶ z} {f g}
    (h : Gleam f u) (k : Gleam g u') : Gleam (f.seq g) (u ≫ u') := by
  unfold Gleam
  filter_upwards [Yard.year_comp u u', h, k] with i e a b
  rw [e]
  exact a.seq b

end Gleam
/-- Raw representative even for zero arrows when width-forward. -/
lemma gleam_exists {H : Hedge M} (h : Hinged H v) {x y : Yard H.st.U v H.region p}
    (w : x.Forward y) (u : x ⟶ y) :
    ∃ f : H.Arrow x.grain y.grain, Gleam f.shoot u := by
  obtain ⟨f,rfl⟩ := h.onto w u
  exact ⟨f, Gleam.caught x y f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
