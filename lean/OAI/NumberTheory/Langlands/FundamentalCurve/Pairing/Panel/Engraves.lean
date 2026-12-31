module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Tags
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Realize

/-! # Harmonic tags on one word -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n} {B : CommAlgCat.{0} k}
  (F : Panel K b B) (m : Metering K) {d : Deco B}

/-- Semantic footprint on one word. -/
def Printed (x : Symbol d) : Prop :=
  ∃ I, ∀ ⦃T : CommAlgCat.{0} k⦄ (f g : B ⟶ T),
    (∀ y ∈ K.word b I, f (F.cut y) = g (F.cut y)) →
    ∀ j, Phi.map f (x j) = Phi.map g (x j)

/-- Section has single-word symbol with harmonic mark. -/
def Engraves (v : K.V n) (s : d.O) : Prop :=
  ∃ x, F.Tagged (m.marking b) x ((m.marking b).vector v) ∧ F.Printed x ∧ Symbol.realize x = s

variable {F m}
namespace Printed

theorem zero : F.Printed (0 : Symbol d) :=
  ⟨∅, by intros; simp⟩

theorem add {x y : Symbol d} (hx : F.Printed x) (hy : F.Printed y) :
    F.Printed (x+y) := by
  classical
  obtain ⟨I,hx⟩ := hx
  obtain ⟨J,hy⟩ := hy
  refine ⟨I ∪ J, ?_⟩
  intro T f g h j
  rw [Symbol.add_apply, map_add, map_add,
    hx f g (fun _ ha => h _ (K.word_mono Finset.subset_union_left ha)),
    hy f g (fun _ ha => h _ (K.word_mono Finset.subset_union_right ha))]

theorem eventually {x : Symbol d} (hx : F.Printed x) :
    ∀ᶠ r in F.folds d, Symbol.map r.hom x = x := by
  obtain ⟨I,hx⟩ := hx
  filter_upwards [F.fixes d I] with r hr
  refine Symbol.ext _ _ (fun j => ?_)
  rw [Symbol.map_apply, hx r.pull (𝟙 B), Phi.map_id]
  intro y hy
  rw [r.map_cut, hr y hy]
  rfl

end Printed

namespace Engraves

theorem zero : F.Engraves m 0 (0 : d.O) :=
  ⟨0, by rw [map_zero]; exact Tagged.zero, .zero, map_zero _⟩

theorem add {s t : d.O} {v w} (h : F.Engraves m v s) (h' : F.Engraves m w t) :
    F.Engraves m (v+w) (s+t) := by
  obtain ⟨x,hx,px,rfl⟩ := h
  obtain ⟨y,hy,py,rfl⟩ := h'
  exact ⟨x+y, by rw [map_add]; exact hx.add hy, px.add py, map_add Symbol.realize x y⟩

theorem sum {ι : Type*} (I : Finset ι) {s : ι → d.O} {v : ι → K.V n}
    (h : ∀ i, F.Engraves m (v i) (s i)) :
    F.Engraves m (∑ i ∈ I, v i) (∑ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h a).add ih

end Engraves
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
