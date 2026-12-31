module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Coordinates
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas

/-!
# Pixel functions on a finite atlas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG CategoryTheory

variable {R : Roster} (S : Shape R) {m : ℕ∞} {A B : R.Alg}

namespace Matrices

section

variable {S} {T U : Type} [CommRing T] [CommRing U]

/-- Entry reading in matrix (false) or inverse (true). -/
def eye (x : S.Matrices T) (b : Bool) : S.Entry → T
  | ⟨i,e,k,l⟩ => Gauge.matrix (if b then (x.block i)⁻¹ else x.block i) e k l

lemma ext_eye {x y : S.Matrices T} (h : ∀ i, x.eye false i = y.eye false i) : x = y := by
  refine ext_block fun i => Gauge.matrix_injective ?_
  ext e k l; exact h ⟨i,e,k,l⟩

lemma eye_map (f : T →+* U) (x : S.Matrices T) (b i) :
    (map f x).eye b i = f (x.eye b i) := by
  obtain ⟨i,e,k,l⟩ := i
  simp only [eye,block_map]
  split
  · rw [← map_inv]; rfl
  · rfl

end
end Matrices

def snapshot (x : S.atlas m A) : S.Matrices (JetRing R.p m A) :=
  Matrices.map (JetRing.map (core.proj R.p A).hom.toRingHom) x

lemma snapshot_map (f : A ⟶ B) (x : S.atlas m A) :
    S.snapshot ((S.atlas m).map f x) =
      Matrices.map (JetRing.map f.hom.toRingHom) (S.snapshot x) :=
  congrArg (fun g => Matrices.map g x) (show
    (JetRing.map _).comp (R.jetMap m f) = (JetRing.map _).comp (JetRing.map _) from by
    rw [Ground.jetMap,← JetRing.map_comp,← JetRing.map_comp]
    congr 1
    exact congrArg (fun g => g.hom.toRingHom) (core.map_proj R.p f))

lemma snapshot_forget {n} (h : n ≤ m) (x : S.atlas m A) :
    S.snapshot ((S.forget h).app x) = Matrices.map (JetRing.lower h) (S.snapshot x) :=
  congrArg (fun g => Matrices.map g x)
    (show (JetRing.map _).comp (JetRing.lower h) = (JetRing.lower h).comp (JetRing.map _)
      from RingHom.ext fun _ => (JetRing.lower_map ..).symm)

variable {ℓ : ℕ}

/-- Finite family indexing both matrices and inverses in all slots. -/
abbrev camera (ℓ : ℕ) := Bool × S.Full ℓ

def pixel (i : S.camera ℓ) (x : S.atlas ℓ A) : A :=
  ((S.snapshot x).eye i.1 i.2.1).coeff i.2.2 (ENat.natCast_lt_natCast.mpr i.2.2.2)

lemma pixel_map (i : S.camera ℓ) (f : A ⟶ B) (x : S.atlas ℓ A) :
    S.pixel i ((S.atlas ℓ).map f x) = f (S.pixel i x) := by
  rw [pixel,snapshot_map,Matrices.eye_map,JetRing.coeff_map]; rfl

private lemma comp_eq (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 A)
    (x : S.Matrices (JetRing R.p m A)) :
    Matrices.map (JetRing.map g.hom.toRingHom)
      (Matrices.map (JetRing.map f.hom.toRingHom) x) = x := by
  rw [← Matrices.map_comp, ← JetRing.map_comp]
  have he : g.hom.toRingHom.comp f.hom.toRingHom = .id A :=
    congrArg (fun z => z.hom.toRingHom) h
  rw [he,JetRing.map_id,Matrices.map_id]

variable [PerfectRing A R.p]

lemma snapshot_bijective : Function.Bijective (S.snapshot (m := m) (A := A)) := by
  let f := core.proj R.p A
  let g := CategoryTheory.inv f
  constructor
  · exact Function.LeftInverse.injective (comp_eq S (m := m) f g (IsIso.hom_inv_id f))
  · exact fun y => ⟨_, comp_eq S g f (IsIso.inv_hom_id f) y⟩

lemma ext_pixel {x y : S.atlas ℓ A} (h : ∀ i, S.pixel i x = S.pixel i y) : x = y :=
  S.snapshot_bijective.injective (Matrices.ext_eye (fun e =>
    JetRing.ext (fun i hi => h (false,e,⟨i,ENat.natCast_lt_natCast.mp hi⟩))))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
