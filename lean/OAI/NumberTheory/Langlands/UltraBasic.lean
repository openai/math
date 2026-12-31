module

public import OAI.NumberTheory.Langlands.LabelUltra

/-!
# Functions on an ultraproduct label kit

* `A.rawUltra B f` takes a raw family; `Lab.Map.ultra` and `Lab.Gate.ultra` the bundled ones.
* `A.Reps B f g`: the family `g` represents `f` (`apply_cls`, `eq_iff`, `comp`, ...).
* `Lab.Map.seq`: chosen representing maps, `reps_seq`. For a marker gate in the limit,
  gate reps may not exist at **every** index. Use the underlying map and
  `Reps.bijective_iff`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Lab

open Filter

variable {I : Type} {F : LabelFamily I} {A B C D : Lab F.kit}

@[elab_as_elim] lemma ind_cls {p : A → Prop} (a : A) (h : ∀ x, p (A.cls x)) : p a := by
  obtain ⟨x, rfl⟩ := A.surjective_cls a
  exact h x

lemma prod_cls (A B : Lab F.kit) (x) :
    (A.prod B).cls x = (A.cls (fun i => (x i).1), B.cls (fun i => (x i).2)) := rfl

namespace Reps

variable {f f' : A → B} {g g' : (i : I) → A.seq i → B.seq i}

lemma apply_cls (h : A.Reps B f g) (x) :
    f (A.cls x) = B.cls (fun i => g i (x i)) := h x

lemma congr (h : A.Reps B f g) (h' : ∀ᶠ i in F.U.f, g i = g' i) :
    A.Reps B f g' := by
  intro x
  rw [h.apply_cls, B.cls_eq_iff]
  exact h'.mono fun _ hi => congrFun hi _


lemma eq_iff (h : A.Reps B f g) (h' : A.Reps B f' g') :
    f = f' ↔ ∀ᶠ i in F.U.f, g i = g' i := by
  simp only [funext_iff, F.U.eventually_forall, ← B.cls_eq_iff, ← h.apply_cls, ← h'.apply_cls]
  exact A.surjective_cls.forall

lemma unique (h : A.Reps B f g) (h' : A.Reps B f' g) : f = f' :=
  (h.eq_iff h').mpr (Eventually.of_forall fun _ => rfl)

lemma injective_iff (h : A.Reps B f g) :
    Function.Injective f ↔ ∀ᶠ i in F.U.f, Function.Injective (g i) := by
  unfold Function.Injective
  rw [F.U.eventually_forall, A.surjective_cls.forall]
  refine forall_congr' fun _ => ?_
  rw [F.U.eventually_forall, A.surjective_cls.forall]
  refine forall_congr' fun _ => ?_
  rw [Ultrafilter.eventually_imp, ← B.cls_eq_iff, ← h.apply_cls, ← h.apply_cls, ← A.cls_eq_iff]

lemma surjective_iff (h : A.Reps B f g) :
    Function.Surjective f ↔ ∀ᶠ i in F.U.f, Function.Surjective (g i) := by
  unfold Function.Surjective
  rw [F.U.eventually_forall, B.surjective_cls.forall]
  refine forall_congr' fun _ => ?_
  rw [F.U.eventually_exists, A.surjective_cls.exists]
  simp only [← B.cls_eq_iff, ← h.apply_cls]

lemma bijective_iff (h : A.Reps B f g) :
    Function.Bijective f ↔ ∀ᶠ i in F.U.f, Function.Bijective (g i) := by
  unfold Function.Bijective
  rw [h.injective_iff, h.surjective_iff, eventually_and]


lemma isMap_iff (h : A.Reps B f g) :
    A.IsMap B f ↔ ∀ᶠ i in F.U.f, (A.seq i).IsMap (B.seq i) (g i) := by
  classical
  constructor
  · rintro ⟨u, (hu : A.Reps B f _)⟩
    filter_upwards [(h.eq_iff hu).mp rfl] with i hi
    rw [hi]
    exact (u i).isMap
  · intro hg
    let u (i : I) : Map (A.seq i) (B.seq i) :=
      if h : _ then ⟨g i, h⟩ else .const _ _ Classical.ofNonempty
    exact ⟨u, h.congr (hg.mono fun i hi => by dsimp [u]; rw [dite_eq_left hi])⟩

lemma id (A : Lab F.kit) : A.Reps A id (fun _ => id) := fun _ => rfl

lemma comp {f' : B → C} {g'} (h' : B.Reps C f' g') (h : A.Reps B f g) :
    A.Reps C (fun x => f' (f x)) (fun i x => g' i (g i x)) := by
  intro x
  simp only [h.apply_cls, h'.apply_cls]

lemma fst (A B : Lab F.kit) : (A.prod B).Reps A Prod.fst (fun _ => Prod.fst) := fun _ => rfl

lemma snd (A B : Lab F.kit) : (A.prod B).Reps B Prod.snd (fun _ => Prod.snd) := fun _ => rfl


lemma pair {f' : A → C} {g'} (h : A.Reps B f g) (h' : A.Reps C f' g') :
    A.Reps (B.prod C) (fun x => (f x, f' x)) (fun i x => (g i x, g' i x)) :=
  fun x => Prod.ext (h x) (h' x)

lemma prod {f' : C → D} {g'} (h : A.Reps B f g) (h' : C.Reps D f' g') :
    (A.prod C).Reps (B.prod D) (fun x => (f x.1, f' x.2)) (fun i x => (g i x.1, g' i x.2)) :=
  (h.comp (fst A C)).pair (h'.comp (snd A C))

end Reps

section
variable (A B) (g : (i : I) → A.seq i → B.seq i)

/-- Take a family of functions to the limit, with no allowedness constraint. -/
def rawUltra (a : A) : B := B.cls (fun i => g i ((A.surjective_cls a).choose i))

lemma reps_rawUltra : A.Reps B (A.rawUltra B g) g := by
  intro x
  rw [rawUltra, B.cls_eq_iff]
  exact (A.cls_eq_iff.mp (A.surjective_cls (A.cls x)).choose_spec).mono
    (fun i hi => congrArg (g i) hi)

@[simp] lemma rawUltra_cls (x) :
    A.rawUltra B g (A.cls x) = B.cls (fun i => g i (x i)) :=
  A.reps_rawUltra B g x
end

namespace Map

lemma exists_reps (f : A.Map B) :
    ∃ g : (i : I) → Map (A.seq i) (B.seq i), A.Reps B f (fun i => g i) := f.isMap

/-- A representing family. -/
def seq (f : A.Map B) (i : I) := f.exists_reps.choose i


lemma reps_seq (f : A.Map B) : A.Reps B f (fun i => f.seq i) :=
  f.exists_reps.choose_spec

lemma apply_cls (f : A.Map B) (x) :
    f (A.cls x) = B.cls (fun i => f.seq i (x i)) :=
  f.reps_seq x

section
variable (A B) (g : (i : I) → Map (A.seq i) (B.seq i))

/-- Take a family of maps to the limit. -/
def ultra : A.Map B :=
  ⟨A.rawUltra B (fun i => g i), g, A.reps_rawUltra _ _⟩

lemma reps_ultra : A.Reps B (ultra A B g) (fun i => g i) :=
  A.reps_rawUltra _ _

@[simp] lemma ultra_cls (x) :
    ultra A B g (A.cls x) = B.cls (fun i => g i (x i)) :=
  reps_ultra A B g x
end

end Map

namespace Gate

section
variable (A B) (g : (i : I) → Gate (A.seq i) (B.seq i))

/-- Take a family of gates to the limit. -/
def ultra : Gate A B :=
  let hf := Map.reps_ultra A B (fun i => (g i).toMap)
  ⟨Equiv.ofBijective _
    (hf.bijective_iff.mpr (Eventually.of_forall fun i => (g i).toEquiv.bijective)),
    (Map.ultra _ _ _).isMap⟩

lemma reps_ultra : A.Reps B (ultra A B g) (fun i => g i) :=
  Map.reps_ultra A B (fun i => (g i).toMap)

@[simp] lemma ultra_cls (x) :
    ultra A B g (A.cls x) = B.cls (fun i => g i (x i)) :=
  reps_ultra A B g x
end


lemma eventually_bijective (e : Gate A B) :
    ∀ᶠ i in F.U.f, Function.Bijective (e.toMap.seq i) :=
  e.toMap.reps_seq.bijective_iff.mp e.toEquiv.bijective

/-- When any gate family exists (in particular when source and target
coincide), this gate can be represented by one. -/
lemma exists_reps (e : Gate A B) (e₀ : (i : I) → Gate (A.seq i) (B.seq i)) :
    ∃ g : (i : I) → Gate (A.seq i) (B.seq i), A.Reps B e (fun i => g i) := by
  classical
  let f := e.toMap.seq
  let g (i : I) : Gate (A.seq i) (B.seq i) :=
    if h : Function.Bijective (f i) then
      ⟨Equiv.ofBijective _ h, (f i).isMap⟩
    else e₀ i
  refine ⟨g, e.toMap.reps_seq.congr ?_⟩
  filter_upwards [e.eventually_bijective] with i hi
  dsimp [g, f]
  rw [dite_eq_left hi]
  rfl

end Gate

end OAI.NumberTheory.Langlands.Lab

namespace OAI.NumberTheory.Langlands

lemma LabelFamily.hasReps {I : Type} (F : LabelFamily I)
    (h : ∀ i, (F.K i).HasReps) : F.kit.HasReps := by
  choose α l hl using h
  let fits (k : (i : I) → α i) (A : Lab F.kit) :=
    ∀ i, Nonempty (Lab.Gate (A.seq i) (l i (k i)))
  let J := {k // ∃ A, fits k A}
  let L (j : J) := j.2.choose
  refine ⟨J, L, fun A => ?_⟩
  choose k hk using fun i => hl i (A.seq i)
  let j : J := ⟨k, A, hk⟩
  have hL : fits k (L j) := j.2.choose_spec
  exact ⟨j, ⟨Lab.Gate.ultra _ _ fun i =>
    (Classical.choice (hk i)).trans (Classical.choice (hL i)).symm⟩⟩

end OAI.NumberTheory.Langlands
