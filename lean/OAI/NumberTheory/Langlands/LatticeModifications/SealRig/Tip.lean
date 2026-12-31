module

public import OAI.NumberTheory.Langlands.DG.Shape.Marks.Refine
public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.DG.Post

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Tip

open Shape

/-! Shape for freely adjoining an arrow of quiver diagrams
with one side (apex) essentially constant. -/

namespace Tip

variable (G : Graph) (b : Bool)

/-- All edges are invertible. -/
def Const {D : DGCat} (x : Diag G.shape D) : Prop :=
  ∀ {i j} (e : G.edge i j), IsIso (x.arm (G.arrow_gen e))

abbrev strip := arrow.tensor G.shape

abbrev side : G.shape.Hom (strip G) := G.shape.inr b

inductive Yes : ∀ {i j}, (strip G).edge i j → Prop
  | edge {i j} (e : G.edge i j) : Yes ((side G b).map (G.gen e))

def marks : (strip G).Marks where
  mark := Yes G b
  arrow := by
    rintro _ _ _ ⟨e⟩
    exact (side G b).arrow (G.arrow_gen e)

/-- Cocone (if b=true) or cone (if b=false). -/
@[instance_reducible] def roof := (marks G b).add

/-- Forget the marks and curry, to an arrow between diagrams. -/
def read (D : DGCat) : Strict (roof G b ⤇ D) (arrow ⤇ G.shape ⤇ D) :=
  (curry _ _ D).comp ((marks G b).incl.pull D)

/-- Boundary shape inclusion (either side). -/
def along (i : Bool) : G.shape.Hom (roof G b) :=
  (marks G b).incl.comp (side G i)

theorem vert_read (D : DGCat) (i : Bool) :
    (vert (K := arrow) _ i).comp (read G b D) = (along G b i).pull D := by
  rw [read, ← Strict.comp_assoc, vert_curry,along,Hom.comp_pull]

variable {D : DGCat}

theorem holds (x : Diag (strip G) D) :
    (marks G b).Holds x ↔ Const G (((curry _ _ D).obj x).ob b) := by
  rw [curry_ob]
  constructor
  · intro h i j e
    rw [Hom.pull_arm]
    exact h _ (.edge e)
  · rintro h i j a ⟨e⟩
    have := h e
    rw [Hom.pull_arm] at this
    exact this

theorem apex (x : Diag (roof G b) D) :
    Const G (((read G b D).obj x).ob b) :=
  (holds G b _).mp ((marks G b).holds x)

theorem realize (x : Diag arrow (G.shape ⤇ D)) (h : Const G (x.ob b)) :
    ∃ y, (read G b D).obj y = x := by
  have r : (curry _ _ D).obj ((uncurry _ _ D).obj x) = x := by
    rw [← Strict.comp_obj,curry_uncurry]
    rfl
  refine ⟨(marks G b).promote _ ((holds G b ((uncurry _ _ D).obj x)).mpr (by rw [r]; exact h)),?_⟩
  rw [read,Strict.comp_obj,Marks.pull_promote,r]

theorem injective : Function.Injective (read G b D).obj := by
  refine Function.Injective.comp (g := (curry _ _ D).obj) ?_ (marks G b).injective
  intro x y e
  have := congrArg (uncurry _ _ D).obj e
  rw [← Strict.comp_obj, ← Strict.comp_obj, uncurry_curry] at this
  exact this

private theorem inj {A B : DGCat} (F : Strict A B) (U : Strict B A)
    (e : U.comp F = .id _) (x y : A.Obj) :
    Function.Injective (@F.map x y) := by
  have : Function.Injective (@(U.comp F).map x y) := by rw [e]; exact fun {_ _} h => h
  exact Function.Injective.of_comp (g := @F.map x y) (f := @U.map _ _) this

private theorem bij {A B : DGCat} (F : Strict A B) (U : Strict B A)
    (e : U.comp F = .id _) (d : F.comp U = .id _) (x y : A.Obj) :
    Function.Bijective (@F.map x y) := by
  have s : Function.Surjective (@(U.comp F).map x y) := by rw [e]; exact fun f => ⟨f,rfl⟩
  refine ⟨inj F U e x y,fun f => ?_⟩
  obtain ⟨g,h⟩ := s (U.map f)
  exact ⟨g,inj U F d _ _ h⟩

private theorem together {A B C : DGCat} (F : Strict A B) (H : Strict B C)
    (f : ∀ x y, Function.Bijective (@F.map x y)) (h : ∀ x y, Function.Bijective (@H.map x y))
    (x y : A.Obj) : Function.Bijective (@(H.comp F).map x y) :=
  (h _ _).comp (f x y)

theorem bijective (x y : Diag (roof G b) D) :
    Function.Bijective (@(read G b D).map x y) :=
  together _ _ (marks G b).bijective
    (bij (curry _ _ D) (uncurry _ _ D) (uncurry_curry ..) (curry_uncurry ..)) x y

end Tip

end Tip

section TipCompat

open Shape

namespace Tip

variable (G : Graph) (b : Bool)

lemma side_mono : (side G b).Mono := by
  refine ⟨fun _ _ e => congrArg Prod.snd e,fun i j => ?_⟩
  let m := (arrow.eps (i := b) (j := b)).smulRight
    (LinearMap.id (R := ℚ) (M := G.shape.edge i j))
  apply Function.LeftInverse.injective (g := Gr.combine m)
  intro x
  change Gr.combine m (Box.pair _ _ (arrow.point b) x) = x
  rw [Gr.combine_pair]
  change arrow.eps (arrow.point b) • x = x
  rw [arrow.eps_point,one_smul]

theorem along_mono (i : Bool) : (along G b i).Mono :=
  ⟨(side_mono G i).1,(side_mono G i).2⟩

variable {A B : DGCat.{0}}

/-- Restriction here records exactly the cocone (or cone) sent to the target;
holds on transformations too. -/
theorem read_pre (x : Diag (roof G b) A) (D : DGCat) :
    (read G b D).comp (x.pre D) =
      (((read G b A).obj x).pre _).comp (postFunctor G.shape A D) := by
  rw [pre_postFunctor,Family.comp]
  unfold read
  rw [Strict.comp_obj, ← Strict.comp_obj, uncurry_curry, Strict.id_obj, DGCat.Obj.pull_pre,
    Strict.comp_assoc]

theorem read_comp (F : Enh A B) (x : Diag (roof G b) A) :
    (read G b B).obj (F.comp x) =
    (F.post G.shape).comp ((read G b A).obj x) := by
  have e := congrArg (fun R => Strict.obj R F) (read_pre G b x B)
  rw [Strict.comp_obj,Strict.comp_obj,postFunctor_obj] at e
  exact e

private lemma natural_aux (K L N : Shape) (r : (K.tensor L).Hom N) (p : Strict A B) :
    ((curry K L B).comp (r.pull B)).comp (p.post N) =
      ((p.post L).post K).comp ((curry K L A).comp (r.pull A)) := by
  rw [Strict.comp_assoc, ← p.post_pull, ← Strict.comp_assoc,curry_post,Strict.comp_assoc]

theorem read_natural (p : Strict A B) :
    (read G b B).comp (p.post _) =
      ((p.post G.shape).post arrow).comp (read G b A) := by
  exact natural_aux _ _ _ (marks G b).incl p

theorem read_post (p : Strict A B) (x : Diag (roof G b) A) :
    (read G b B).obj ((p.post _).obj x) =
    ((p.post G.shape).post arrow).obj ((read G b A).obj x) := by
  rw [← Strict.comp_obj,read_natural, Strict.comp_obj]

lemma side_read (i : Bool) (x : Diag (roof G b) A) :
    ((along G b i).pull A).obj x = ((read G b A).obj x).ob i := by
  rw [← vert_read]
  rfl

/-- Lift a tip if the underlying arrow of quiver diagrams lifts,
through a conservative strict functor. -/
lemma rise (p : Strict A B) (cons : ∀ ⦃X Y : A.Obj⦄ (f : X ⟶ Y), IsIso (p.h.map f) → IsIso f)
    (i : Bool) (a : Diag G.shape A) (y : Diag (roof G b) B)
    (lift : ∃ t, t.ob i = a ∧ ((p.post G.shape).post arrow).obj t = (read G b B).obj y) :
    ∃ x, ((along G b i).pull A).obj x = a ∧ (p.post (roof G b)).obj x = y := by
  obtain ⟨t,h,e⟩ := lift
  have c : Const G (t.ob b) := by
    have := @apex G b B y
    rw [← e] at this
    intro _ _ k
    apply cons
    rw [← p.post_arm]
    exact this k
  obtain ⟨x,rfl⟩ := realize G b t c
  exact ⟨x,(side_read G b i x).trans h,injective G b ((read_post G b p x).trans e)⟩

end Tip

end TipCompat

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
