module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Assemble
public import OAI.NumberTheory.Langlands.ChangeMap

import OAI.NumberTheory.Langlands.LatticeModifications.ShiftMod

/-! # Base change for mosaic assembly -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open scoped Pointwise

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
variable {n : ℕ} {E : Type} {w : List (Step n E)}
variable {z : R} {π : R →+* B}
variable {R' B' V' : Type} [CommRing R'] [CommRing B'] [AddCommGroup V'] [Module R' V']
variable {z' : R'} {π' : R' →+* B'} {σ : R →+* R'} {τ : B →+* B'}

variable (ez : σ z = z') (f : E → V →ₛₗ[σ] V') (h : Inverts z V) (h' : Inverts z' V')
    {a : Mosaic w}

include ez

lemma norm_span (X : Placements w (Submodule R V)) (b : Polygon w) (v : b.Vertex) :
    b.normPath h' (fun i e => spanMap (f e) (X i e)) v =
      spanMap (f b.factor) (b.normPath h X v) :=
  (h.span_shift _ h' _ ez _).symm

lemma Returns.span (X : Placements w (Submodule R V)) (hx : a.Returns h X) :
    a.Returns h' (fun i e => spanMap (f e) (X i e)) := by
  intro b hb
  rw [Polygon.Returns, norm_span ez f h, norm_span ez f h, hx b hb,
    spanMap_smul, ez]

variable (H : Leg z π) (H' : Leg z' π') (eqn : τ.comp π = π'.comp σ)
    {L : E → Submodule R V} {L' : E → Submodule R' V'}
    (hl : ∀ e x, x ∈ L e → f e x ∈ L' e)
    (hb : ∀ e, IsBC ((f e).restrict (hl e)))

lemma span_assemble (F : a.Flags π L) :
    (fun i e => spanMap (f e) (assemble H h F i e)) =
      assemble (a := a) H' h' (L := L')
        (fun b => FlagPoint.map ((hb b.val.factor).change eqn) (F b)) := by
  apply Assembled.eq_assemble
  refine ⟨fun e i hi => ?_, fun b => funext fun v => ?_⟩
  · rw [(assembled H h F).boundary _ _ hi, h.span_shift _ h' _ ez,
      (hb e).spanMap_eq]
  · rw [norm_span ez f h, (assembled H h F).block b]
    exact (modify_map eqn ez (hl _) (hb _) H H' ((F b).project v)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
