module

public import OAI.NumberTheory.Langlands.Ghost
public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Cover
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme

import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # Ghost and regular sections on principal covers -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
open AG _root_.WittVector Matrix

variable {k : Type} [CommRing k] {p n : ℕ} [Fact p.Prime] {A B C : CommAlgCat.{0} k}

open Space
variable {ι : Type} {s : ι → A} {X : Space k}

lemma Cover.localize (hs : Cover s)
    {P : ∀ {B : CommAlgCat.{0} k}, (A ⟶ B) → Prop}
    (h : ∀ i {B} (g : AwayAlg (s i) ⟶ B), P (toAway _ ≫ g)) : ZLocal A P := by
  intro q
  obtain ⟨i,hi⟩ := hs q
  refine ⟨_,hi, ?_⟩
  intro B f hf
  obtain ⟨g,rfl⟩ := exists_liftAway _ f hf
  exact h i g

lemma Cover.ext [ZariskiSep X] (hs : Cover s) {x y : X A}
    (h : ∀ i, X.map (toAway (s i)) x = X.map (toAway (s i)) y) : x = y :=
  LocEq.eq (hs.localize fun i _ g ↦ by rw [map_comp, map_comp, h])

variable [ZeroCast k p] [PerfectRing k p] [PerfectRing A p]

variable (p) in
lemma Cover.glue [Zariski X] (hs : Cover s) (x : ∀ i, X (AwayAlg (s i)))
    (h : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
      X.map (liftAway _ f hi) (x i) = X.map (liftAway _ f hj) (x j)) :
    ∃ y : X A, ∀ i, X.map (toAway (s i)) y = x i := by
  let R {B : CommAlgCat.{0} k} (f : A ⟶ B) (y : X B) : Prop :=
    ∃ i g, toAway (s i) ≫ g = f ∧ X.map g (x i) = y
  suffices hu : ∀ {B : CommAlgCat.{0} k} {f : A ⟶ B} {x y}, R f x → R f y → x = y by
    obtain ⟨y,hy⟩ := Zariski.exists_point R
      (by rintro _ _ f _ _ ⟨i,g,rfl,rfl⟩; exact ⟨i,g ≫ f, by simp, map_comp ..⟩)
      hu (hs.localize fun i _ g ↦ ⟨_,i,g,rfl,rfl⟩)
    exact ⟨y, fun i ↦ hy _ _ ⟨i,𝟙 _,by simp,map_id ..⟩⟩
  rintro B f _ _ ⟨i,a,ea,rfl⟩ ⟨j,b,eb,rfl⟩
  have := perfectRing_away p (s i)
  have := perfectRing_away p (s j)
  have ea' : toAway (s i) ≫ core.lift p a = core.lift p f := core.ext p (by simp [ea])
  have eb' : toAway (s j) ≫ core.lift p b = core.lift p f := core.ext p (by simp [eb])
  have e := h (core.lift p f) i j (ea' ▸ isUnit_comp_toAway ..) (eb' ▸ isUnit_comp_toAway ..)
  replace e := congrArg (X.map (core.proj p B)) e
  rw [← map_comp, ← map_comp] at e
  convert e using 2 <;>
    rw [← cancel_epi (toAway _), toAway_liftAway_assoc] <;> simp [ea,eb]

variable (p) in
lemma Cover.scalar (hs : Cover s) (x : ∀ i, AwayAlg (s i))
    (h : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
      liftAway _ f hi (x i) = liftAway _ f hj (x j)) :
    ∃ y : A, ∀ i, toAway (s i) y = x i := by
  let D := CommAlgCat.of k (Polynomial k)
  let x' (i) : D ⟶ AwayAlg (s i) := CommAlgCat.ofHom (Polynomial.aeval (x i))
  obtain ⟨y,hy⟩ := hs.glue (X := Spec D) p x' (by
    intro B _ f i j hi hj
    change x' i ≫ _ = x' j ≫ _
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    change liftAway _ f hi (Polynomial.aeval (x i) Polynomial.X) =
      liftAway _ f hj (Polynomial.aeval (x j) Polynomial.X)
    rw [Polynomial.aeval_X, Polynomial.aeval_X, h f i j hi hj])
  change D ⟶ A at y
  refine ⟨y Polynomial.X, fun i ↦ ?_⟩
  have e : y ≫ toAway (s i) = x' i := hy i
  change (y ≫ toAway (s i)) Polynomial.X = _
  rw [e]
  exact Polynomial.aeval_X _

lemma Cover.regular (hs : Cover s) (x : Ghost p A)
    (h : ∀ i, ∃ y : WittVector p (AwayAlg (s i)),
      algebraMap _ _ y = Ghost.res (toAway (s i)) x) :
    ∃ y : WittVector p A, algebraMap _ _ y = x := by
  choose y hy using h
  have e {B : CommAlgCat.{0} k} (f : A ⟶ B) (i) (hi) :
      algebraMap _ _ (w (liftAway _ f hi) (y i)) = Ghost.res f x := by
    rw [w, ← Ghost.map_witt, hy, ← Ghost.res, Ghost.res_comp, toAway_liftAway]
  choose a ha using fun n ↦ hs.scalar p (fun i ↦ (y i).coeff n) (by
    intro B _ f i j hi hj
    exact congrArg (fun z ↦ z.coeff n) (Ghost.witt_injective _ _
      ((e f i hi).trans (e f j hj).symm)))
  refine ⟨mk p a, hs.ext (X := Ghost.space p k) (fun i ↦ ?_)⟩
  change Ghost.map (toAway (s i)).hom.toRingHom _ = Ghost.res _ x
  rw [Ghost.map_witt, ← hy]
  congr 1
  ext n
  exact ha n i

end OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
