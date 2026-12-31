module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Coordinates
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Group.Pi.Units

/-!
# Coordinates in the divided matrix and edge groups

`Ink`: tuple of matrices indexed by blocks. Both vertex matrices and actors
(fitting given tags) use one ink worth of free coordinates, subject to
determinant being a unit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace Shape

variable {R : Roster} {S : Shape R} {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

abbrev Ink (S : Shape R) (A : Type) [CommRing A] :=
  (b : S.Block) → MatFamily b.count b.Factors A

namespace Ink

def map (f : A →+* B) (x : S.Ink A) : S.Ink B := fun b => MatFamily.map f (x b)

def tint (x : S.Ink A) : A :=
  ∏ b : S.Block, ∏ e : b.Factors, (x b e).det

lemma tint_unit (x : S.Ink A) :
    IsUnit (tint x) ↔ ∀ b, IsUnit (x b) := by
  simp [tint, IsUnit.prod_iff, Pi.isUnit_iff, Matrix.isUnit_iff_isUnit_det]

lemma map_tint (f : A →+* B) (x : S.Ink A) :
    f (tint x) = tint (map f x) := by
  simp only [tint,map_prod,RingHom.map_det]
  rfl

def write (x : S.Matrices A) : S.Ink A := fun b => Gauge.matrix (Matrices.block x b)

lemma write_map (f : A →+* B) (x : S.Matrices A) :
    write (Matrices.map f x) = map f (write x) := by
  ext b
  simp only [write,map,Matrices.block_map,Gauge.matrix_map]

lemma write_inj {x y : S.Matrices A} (h : write x = write y) : x = y :=
  Matrices.ext_block fun b => Gauge.matrix_injective (congrFun h b)

lemma write_range (x : S.Ink A) : (∃ y, write y = x) ↔ IsUnit (tint x) := by
  rw [tint_unit]
  constructor
  · rintro ⟨y,rfl⟩ b; exact Step.matrix_isUnit _
  · intro h
    choose g hg using fun b => Step.exists_gauge (h b)
    exact ⟨Matrices.pack g,funext fun b => by simpa [write] using hg b⟩

def draw (a : S.Changes A) : S.Ink A
  | .inl p =>
    let s := (S.profile p.1).step p.2
    let g := (a p.1).1 p.2
    fun e => Matrix.of fun i j =>
      if s.High e i ∧ ¬ s.High e j then Gauge.matrix g.2 e i j
      else Gauge.matrix g.1 e i j
  | .inr i => Gauge.matrix (a i).2

def near (t : S.Panel → A) (x : S.Ink A) : S.Ink A
  | .inl p => ((S.profile p.1).step p.2).near (t p) (x (.inl p))
  | .inr i => x (.inr i)

lemma map_near (f : A →+* B) {t : S.Panel → A} {t' : S.Panel → B}
    (h : ∀ p, f (t p) = t' p) (x : S.Ink A) :
    map f (near t x) = near t' (map f x) := by
  funext b
  cases b with
  | inl p => simp [map,near,Step.map_near,h]
  | inr _ => rfl

lemma draw_map (f : A →+* B) (a : S.Changes A) :
    draw (Changes.map f a) = map f (draw a) := by
  funext b
  cases b with
  | inl p =>
    ext e i j
    simp only [draw,map,Matrix.of_apply,MatFamily.map_apply,RingHom.mapMatrix_apply,
      Matrix.map_apply]
    split <;> rfl
  | inr _ => rfl

variable {t : S.Panel → A} {a b : S.Changes A}

def edge (ha : a.Fit t) (p : S.Panel) : ((S.profile p.1).step p.2).Edge (t p) :=
  ⟨_,ha p.1 p.2⟩

lemma draw_inj (ha : a.Fit t) (hb : b.Fit t) (h : draw a = draw b) : a = b := by
  funext i
  refine Prod.ext (funext fun j => ?_) (Gauge.matrix_injective (congrFun h (.inr i)))
  exact congrArg Subtype.val (Step.Edge.raw_injective (a₁ := edge ha ⟨i,j⟩) (a₂ := edge hb ⟨i,j⟩)
    (congrFun h (.inl ⟨i,j⟩)))

lemma draw_range (t : S.Panel → A) (x : S.Ink A) :
    (∃ a : S.Changes A, a.Fit t ∧ draw a = x) ↔ IsUnit (tint (near t x)) := by
  rw [tint_unit]
  constructor
  · rintro ⟨a,ha,rfl⟩ (p|i)
    · have h := (edge ha p).near_raw
      exact (congrArg IsUnit h).mpr (Step.matrix_isUnit _)
    · exact Step.matrix_isUnit _
  · intro h
    choose e he using fun p : S.Panel => Step.Edge.exists_raw
      (s := (S.profile p.1).step p.2) (t := t p) (a := x (.inl p)) (h (.inl p))
    choose g hg using fun i => Step.exists_gauge (a := x (.inr i)) (h (.inr i))
    refine ⟨fun i => (fun j => (e ⟨i,j⟩).val, g i), fun i j => (e ⟨i,j⟩).property, ?_⟩
    funext b
    cases b with
    | inl p => exact he p
    | inr i => exact hg i

lemma lift_draw {f : A →+* B} (hf : IsLocalHom f) {t' : S.Panel → B}
    (e : ∀ p, f (t p) = t' p) {a' : S.Changes B} (ha' : a'.Fit t') (x : S.Ink A)
    (h : map f x = draw a') :
    ∃ a : S.Changes A, a.Fit t ∧ draw a = x ∧ Changes.map f a = a' := by
  have := hf
  have he : IsUnit (tint (near t x)) := by
    rw [← isUnit_map_iff f, map_tint, map_near _ e, h]
    exact (draw_range ..).mp ⟨_,ha',rfl⟩
  obtain ⟨a,ha,rfl⟩ := (draw_range ..).mpr he
  exact ⟨_,ha,rfl,draw_inj (ha.map f e) ha' ((draw_map ..).trans h)⟩

lemma lift {f : A →+* B} (hf : IsLocalHom f) (hs : Function.Surjective f)
    {t' : S.Panel → B} (e : ∀ p, f (t p) = t' p) {a' : S.Changes B} (ha' : a'.Fit t') :
    ∃ a : S.Changes A, a.Fit t ∧ Changes.map f a = a' := by
  choose x hx using fun b => Step.surjective_map_mat hs (draw a' b)
  obtain ⟨a,ha,_,h⟩ := lift_draw hf e ha' x (funext hx)
  exact ⟨_,ha,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ink
