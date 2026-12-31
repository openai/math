module

public import OAI.RepresentationTheory.Langlands.MatRep

/-!
# Affine readings in hidden coordinates

A stage will be used over local integers. Besides the given representation
V, it carries R. The reading O is an output of R, hence obtainable by
an encoder. Reading in the other frame also comes from R via a fixed J.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open RepresentationTheory.Langlands
open _root_.Matrix

abbrev HiddenDim (n m : ℕ) := Fin n ⊕ Fin n ⊕ Fin m

structure Stage (A : Type) [CommRing A] (G : Type) [Group G] (n m : ℕ) where
  V : MatRep A G (Fin n)
  R : MatRep A G (HiddenDim n m)
  P : Matrix (Fin n) (HiddenDim n m) A
  J : Matrix (HiddenDim n m) (HiddenDim n m) A
  T : Matrix (HiddenDim n m) (Fin n) A

namespace Stage

def Detect {G I J A : Type} [DecidableEq J] [Zero A] [One A]
    (o : G → Matrix I J A) : Prop :=
  ∀ j : J, ∃ (g : G) (i : I), ∀ j', o g i j' = if j = j' then 1 else 0

variable {A G : Type} [CommRing A] [Group G] {n m : ℕ} (b : Stage A G n m)

def O (g : G) := b.P * b.R g
def C (g : G) := (b.O g).submatrix id (Sum.inr ∘ Sum.inr)

@[simp] lemma O_one : b.O 1 = b.P := by simp [O]

structure Valid : Prop where
  mult (f g) : b.O (f*g) = b.V f * b.O g + (b.O f - b.V f * b.O 1)
  tilde (g) : b.V g⁻¹ * b.O g = b.O g⁻¹ * b.J
  surj (g) : b.O g * b.T = 1

structure Centered (u : G) : Prop where
  hor (g) : (b.O g).submatrix id Sum.inl = b.V g
  ver (g) : (b.O g).submatrix id (Sum.inr ∘ Sum.inl) = 1
  cocycle (f g) : b.C (f*g) = b.V f * b.C g + b.C f
  detect : Detect b.C
  center : b.C u = 0
  det : det (1 - b.V u) ≠ 0

variable {H : Type} [Group H]

def comp (f : H →* G) : Stage A H n m :=
  ⟨b.V.comp f, b.R.comp f, b.P,b.J,b.T⟩

variable {b} {f : H →* G}

lemma Valid.comp (h : b.Valid) (f : H →* G) : (b.comp f).Valid := by
  have o g : (b.comp f).O g = b.O (f g) := rfl
  have v g : (b.comp f).V g = b.V (f g) := rfl
  constructor
  · intro a g; rw [o,o,o,o,v,map_mul,map_one]; exact h.mult _ _
  · intro g; rw [v,o,o,map_inv]; exact h.tilde _
  · exact fun _ => h.surj _

lemma Detect.comp (h : Detect b.O) (r : Function.Surjective f) :
    Detect (b.comp f).O := by
  intro j
  obtain ⟨g,i,h⟩ := h j
  obtain ⟨a,rfl⟩ := r g
  exact ⟨a,i,h⟩

lemma Centered.comp {u : H} (h : b.Centered (f u)) (r : Function.Surjective f) :
    (b.comp f).Centered u := by
  refine ⟨fun _ => h.hor _,fun _ => h.ver _,?_,?_,h.center,h.det⟩
  · intro a g; change b.C (f _) = _; rw [map_mul]; exact h.cocycle _ _
  · intro j
    obtain ⟨g,i,h⟩ := h.detect j
    obtain ⟨a,rfl⟩ := r g
    exact ⟨a,i,h⟩

variable {B : Type} [CommRing B]

structure Maps (f : A →+* B) (a : Stage A G n m) (b : Stage B G n m) : Prop where
  V (g) : (a.V g).map f = b.V g
  R (g) : (a.R g).map f = b.R g
  P : a.P.map f = b.P
  J : a.J.map f = b.J
  T : a.T.map f = b.T

namespace Maps
variable {φ : A →+* B} {a : Stage A G n m} {z : Stage B G n m}
    (h : Maps φ a z)

include h

lemma O (g) : (a.O g).map φ = z.O g := by
  unfold Stage.O; rw [Matrix.map_mul,h.P,h.R]

lemma C (g) : (a.C g).map φ = z.C g :=
  congrArg (fun x => x.submatrix id (Sum.inr ∘ Sum.inr)) (h.O g)

variable (inj : Function.Injective φ)
include inj

lemma valid (v : z.Valid) : a.Valid := by
  constructor
  · intro f g; apply Matrix.map_injective inj; dsimp only
    rw [Matrix.map_add φ (map_add _),Matrix.map_sub φ (map_sub _),Matrix.map_mul,Matrix.map_mul,h.O,h.V,h.O,h.O,h.O]
    exact v.mult _ _
  · intro g; apply Matrix.map_injective inj; dsimp only
    rw [Matrix.map_mul,Matrix.map_mul,h.V,h.O,h.O,h.J]
    exact v.tilde _
  · intro g; apply Matrix.map_injective inj; dsimp only
    rw [Matrix.map_mul,h.O,h.T,Matrix.map_one φ (map_zero _) (map_one _)]
    exact v.surj _

omit h [Group G] in
lemma detect_of_map {I J : Type} [DecidableEq J] {o : G → Matrix I J A}
    {p : G → Matrix I J B} (e : ∀ g, (o g).map φ = p g) (d : Detect p) : Detect o := by
  intro j
  obtain ⟨g,i,d⟩ := d j
  refine ⟨g,i,fun k => inj ?_⟩
  simpa [← e,apply_ite] using d k

lemma detect (d : Detect z.O) : Detect a.O :=
  detect_of_map inj h.O d

lemma centered {u} (d : z.Centered u) : a.Centered u := by
  refine ⟨fun g => Matrix.map_injective inj ?_,fun g => Matrix.map_injective inj ?_,
    fun f g => Matrix.map_injective inj ?_,detect_of_map inj h.C d.detect,
    Matrix.map_injective inj ?_,fun e => d.det ?_⟩
  · dsimp only; rw [← Matrix.submatrix_map,h.O,h.V]; exact d.hor _
  · dsimp only; rw [← Matrix.submatrix_map,h.O,Matrix.map_one φ (map_zero _) (map_one _)]; exact d.ver _
  · dsimp only; rw [Matrix.map_add φ (map_add _),Matrix.map_mul,h.V,h.C,h.C,h.C]; exact d.cocycle _ _
  · dsimp only; rw [h.C,d.center,Matrix.map_zero φ (map_zero _)]
  · rw [← h.V,← Matrix.map_one φ (map_zero _) (map_one _),← Matrix.map_sub φ (map_sub _)]
    change (φ.mapMatrix _).det = _; rw [← RingHom.map_det,e,map_zero]

end Maps
end Stage
end OAI.NumberTheory.Langlands.Reel
