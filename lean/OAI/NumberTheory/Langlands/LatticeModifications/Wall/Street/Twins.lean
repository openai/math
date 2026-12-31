module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex

/-!
# Fiber-square lifting of pilot matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {f g : B →+* A} {h : A →+* C}
  {n : ℕ} {E : Type}

structure Twins (h : A →+* C) (f g : B →+* A) : Prop where
  square : h.comp f = h.comp g
  pair (a b) : h a = h b → ∃ x, f x = a ∧ g x = b
  ext {a b} : f a = f b → g a = g b → a = b

lemma twins (h : A →+* C) :
    ∃ (B : Type) (_ : CommRing B) (f g : B →+* A), Twins h f g := by
  let R := (h.comp (RingHom.fst A A)).eqLocus (h.comp (RingHom.snd A A))
  exact ⟨R, inferInstance, (RingHom.fst A A).comp R.subtype, (RingHom.snd A A).comp R.subtype,
    RingHom.ext fun x => x.property,
    fun a b e => ⟨⟨(a,b), e⟩, rfl, rfl⟩,
    fun e e' => Subtype.ext (Prod.ext e e')⟩

namespace Twins

variable (t : Twins h f g)
include t

lemma reg {z : B} (hf : IsRegular (f z)) (hg : IsRegular (g z)) : IsRegular z := by
  suffices a : IsRightRegular z by exact ⟨a.left_of_commute (Commute.all _),a⟩
  intro x y e
  exact t.ext (hf.2 (by simpa using congrArg f e)) (hg.2 (by simpa using congrArg g e))

lemma family (x y : MatFamily n E A) (he : MatFamily.map h x = MatFamily.map h y) :
    ∃ z, MatFamily.map f z = x ∧ MatFamily.map g z = y := by
  choose z hz hz' using fun e i j => t.pair (x e i j) (y e i j) (congrArg (fun m => m e i j) he)
  exact ⟨fun e => Matrix.of (z e), funext fun e => Matrix.ext (hz e),
    funext fun e => Matrix.ext (hz' e)⟩

lemma family_ext {x y : MatFamily n E B} (he : MatFamily.map f x = MatFamily.map f y)
    (he' : MatFamily.map g x = MatFamily.map g y) :
    x = y :=
  funext fun e => Matrix.ext fun i j =>
    t.ext (congrArg (fun m => m e i j) he) (congrArg (fun m => m e i j) he')

open Gauge

lemma gauge (x y : Gauge n E A) (he : map h x = map h y) :
    ∃ z, map f z = x ∧ map g z = y := by
  obtain ⟨z,hz,hz'⟩ := t.family (matrix x) (matrix y) (by rw [← matrix_map, ← matrix_map, he])
  obtain ⟨u,hu,hu'⟩ := t.family (matrix x⁻¹) (matrix y⁻¹)
    (by rw [← matrix_map, ← matrix_map, map_inv _ x, map_inv _ y, he])
  have zu : z * u = 1 := by apply t.family_ext <;> simp [hz,hz',hu,hu']
  have uz : u * z = 1 := by apply t.family_ext <;> simp [hz,hz',hu,hu']
  refine ⟨ofMatrix z u zu uz, matrix_injective ?_, matrix_injective ?_⟩ <;> simp [hz,hz']

lemma vertex {P : Profile n E} (x y : P.VertexData A) (he : VertexData.map h x = VertexData.map h y) :
    ∃ z, VertexData.map f z = x ∧ VertexData.map g z = y := by
  obtain ⟨l,lf,lg⟩ := t.gauge x.last y.last (congrArg VertexData.last he)
  choose b bf bg using fun i => t.gauge (x.before i) (y.before i) (congrArg (·.before i) he)
  exact ⟨(b,l), VertexData.ext bf lf, VertexData.ext bg lg⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Twins
