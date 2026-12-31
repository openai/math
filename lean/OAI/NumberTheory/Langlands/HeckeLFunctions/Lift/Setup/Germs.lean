module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Ring of meromorphic sequences

Paper 3 §25, 𝒩. Equality means tail equality after a common deletion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


def thread {A B : CommAlgCat.{0} k} (f : A ⟶ B) : (ℕ → A) →+* (ℕ → B) where
  toFun x i := f (x i)
  map_mul' _ _ := funext fun _ => map_mul f.hom ..
  map_add' _ _ := funext fun _ => map_add f.hom ..
  map_zero' := funext fun _ => map_zero f.hom
  map_one' := funext fun _ => map_one f.hom

lemma thread_apply {A B : CommAlgCat.{0} k} (f : A ⟶ B) (x i) :
    thread f x i = f (x i) := rfl

lemma thread_comp {A B C : CommAlgCat.{0} k} (f : A ⟶ B) (g : B ⟶ C) (x) :
    thread (f ≫ g) x = thread g (thread f x) := rfl

private def tassel {A B : CommAlgCat.{0} k} (f : A ⟶ B) :
    Germ (atTop : Filter ℕ) A →+* Germ (atTop : Filter ℕ) B where
  toFun := Germ.map f
  map_mul' x y := Germ.inductionOn₂ x y fun x y => congrArg Germ.ofFun (map_mul (thread f) x y)
  map_add' x y := Germ.inductionOn₂ x y fun x y => congrArg Germ.ofFun (map_add (thread f) x y)
  map_one' := congrArg Germ.ofFun (map_one (thread f))
  map_zero' := congrArg Germ.ofFun (map_zero (thread f))

variable (X : D.Test)

abbrev WireSeq (s : U.ord.S) := ℕ → U.ord.O s X

private abbrev Node (s : U.ord.S) :=
  Germ (atTop : Filter ℕ) (U.ord.O s X)

private def flow (s t : U.ord.S) (h : s ≤ t) : Node U X s →+* Node U X t :=
  tassel (U.ord.res h X)

lemma res_id (s : U.ord.S) : U.ord.res (le_refl s) X = 𝟙 _ :=
  Reg.resO_refl _

private instance : DirectedSystem (Node U X) (flow U X · · ·) where
  map_self _ x := Germ.inductionOn x fun x =>
    congrArg Germ.ofFun (show thread (U.ord.res (le_refl _) X) x = x by rw [res_id]; rfl)
  map_map _ _ _ h h' x := Germ.inductionOn x fun x =>
    congrArg Germ.ofFun (show thread (U.ord.res h' X) (thread (U.ord.res h X) x) = thread (U.ord.res (h.trans h') X) x by
      rw [← thread_comp, U.ord.res_res])

/-- Sequence ring. -/
@[no_expose] def N := DirectLimit (Node U X) (flow U X)

@[no_expose] instance : CommRing (U.N X) := by unfold N; infer_instance

/-- Map from sequences over a fixed deletion. -/
@[no_expose] def reel (s) : WireSeq U X s →+* U.N X :=
  (DirectLimit.Ring.of (Node U X) (flow U X) s).comp (Germ.coeRingHom atTop)

variable {U X} {s t : U.ord.S}

/-- Equality modulo a common deletion and common tail. -/
lemma reel_eq (x y) :
    U.reel X s x = U.reel X t y ↔
      ∃ u, ∃ h : s ≤ u, ∃ h' : t ≤ u,
        thread (U.ord.res h X) x =ᶠ[atTop] thread (U.ord.res h' X) y := by
  refine Quotient.eq.trans ?_
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => Germ.coe_eq

lemma via_reel (x : U.N X) : ∃ s y, U.reel X s y = x := by
  refine DirectLimit.induction (U.flow X) (fun s x => ?_) x
  exact Germ.inductionOn x (fun y => ⟨s,y,rfl⟩)

lemma reel_tail {x y} (h : x =ᶠ[atTop] y) : U.reel X s x = U.reel X s y :=
  (reel_eq ..).mpr ⟨s,le_rfl,le_rfl, by rw [res_id]; exact h⟩

lemma reel_res (h : s ≤ t) (x) :
    U.reel X t (thread (U.ord.res h X) x) = U.reel X s x :=
  (reel_eq ..).mpr ⟨t,le_rfl,h, by rw [res_id]; exact EventuallyEq.refl ..⟩

lemma reel_two (x y : U.N X) :
    ∃ s a b, U.reel X s a = x ∧ U.reel X s b = y := by
  obtain ⟨s,a,rfl⟩ := via_reel x
  obtain ⟨t,b,rfl⟩ := via_reel y
  exact ⟨s ⊔ t,_,_,reel_res le_sup_left _,reel_res le_sup_right _⟩

variable {A : Type} [CommRing A]

lemma draft_reel (g : ∀ s, WireSeq U X s →+* A)
    (tail : ∀ s x y, x =ᶠ[atTop] y → g s x = g s y)
    (res : ∀ s t (h : s ≤ t) x, g t (thread (U.ord.res h X) x) = g s x) :
    ∃ φ : U.N X →+* A, ∀ s x, φ (U.reel X s x) = g s x := by
  choose i w hw using fun x : U.N X => via_reel x
  let φ x := g (i x) (w x)
  have e s x : φ (U.reel X s x) = g s x := by
    obtain ⟨t,h,h',hh⟩ := (reel_eq ..).mp (hw (U.reel X s x))
    unfold φ
    exact (res _ _ h _).symm.trans ((tail _ _ _ hh).trans (res _ _ h' _))
  exact ⟨{
    toFun := φ
    map_mul' x y := by
      obtain ⟨s,a,b,rfl,rfl⟩ := reel_two x y
      rw [e,e,← map_mul,e,map_mul]
    map_add' x y := by
      obtain ⟨s,a,b,rfl,rfl⟩ := reel_two x y
      rw [e,e,← map_add,e,map_add]
    map_zero' := by simpa using e ⊥ 0
    map_one' := by simpa using e ⊥ 1
  },e⟩

/-! ## Pullback -/

variable (U) {Y Z : D.Test}

private lemma pull_reel (f : Y ⟶ X) :
    ∃ φ : U.N X →+* U.N Y, ∀ s x, φ (U.reel X s x) =
      U.reel Y s (thread (U.ord.pull s f) x) := by
  refine draft_reel (fun s => (U.reel Y s).comp (thread _)) ?_ ?_
  · exact fun s _ _ h => reel_tail (h.mono fun _ hi => congrArg (U.ord.pull s f) hi)
  · intro s t h x
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← thread_comp, ← U.ord.pull_res, thread_comp, reel_res]

/-- Restriction. -/
@[no_expose] def np (f : Y ⟶ X) := (U.pull_reel f).choose

lemma np_reel (f : Y ⟶ X) (s x) : U.np f (U.reel X s x) =
    U.reel Y s (thread (U.ord.pull s f) x) :=
  (U.pull_reel f).choose_spec ..

lemma np_comp (f : Y ⟶ X) (g : Z ⟶ Y) (x) :
    U.np g (U.np f x) = U.np (g ≫ f) x := by
  obtain ⟨s,x,rfl⟩ := via_reel x
  rw [np_reel,np_reel,np_reel,← thread_comp,U.ord.pull_pull]

lemma np_id (x) : U.np (𝟙 X) x = x := by
  obtain ⟨s,x,rfl⟩ := via_reel x
  rw [np_reel,U.ord.pull_id]
  rfl

/-- Underlying presheaf. -/
def pages : D.Testᵒᵖ ⥤ Type where
  obj X := U.N X.unop
  map f := ↾(U.np f.unop)
  map_id X := by ext; exact np_id ..

  map_comp f g := by ext; exact (np_comp ..).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
