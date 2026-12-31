module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.SlideOverlap

/-!
# Transitions over overlaps
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

open _root_.OAI.NumberTheory.Langlands.Witt

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} {E : Type}
  {P : Profile n E} (π : Equiv.Perm E)
  (c : P.Panel → Tag p K)

lemma along_comp (f : A →ₐ[K] B) (g : B →ₐ[K] D) :
    along π c (g.comp f) = (along π c g).comp (along π c f) := by
  have e : map (g.comp f) = (map g).comp (map f) :=
    RingHom.ext fun _ => map_comp ..
  apply Tags.Hom.ext (congrArg (WittVector.map (p:=p)) e)
  have w : ∀ (f g : A.ball →+* D.ball) (d : ℝ)
      (h : DepthBound p f 1) (j : DepthBound p g d), f = g → Frame.map f h = Frame.map g j := by
    rintro _ _ _ _ _ rfl; exact Frame.map_eq ..
  exact (w _ _ _ (mapBd _) ((mapBd g).comp (mapBd f)) e).trans
    (Frame.map_comp (mapBd g) (mapBd f))

variable {π c}

lemma overlap_along
    (v : (A.tags π c).Framed) (w : (B.tags π c).Framed)
    (f : A →ₐ[K] D) (g : B →ₐ[K] D) :
    (∀ x : D.pt, v.string.map (sample π c (x.comp f)) =
      w.string.map (sample π c (x.comp g))) ↔
    ∃! a, (v.map (along π c f)).act a = w.map (along π c g) := by
  simp_rw [sample_along, Tags.String.map_comp]
  rw [← overlap, Tags.Framed.map_string, Tags.Framed.map_string]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip
