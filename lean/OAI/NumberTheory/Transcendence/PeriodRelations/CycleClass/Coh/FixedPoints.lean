module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.FixedPoint
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Lefschetz
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Embedding

/-!
# Lefschetz number as the number of fixed points
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

namespace Strong

variable [CharZero E] [ChernIdentities.{u}] [CycleIntersection]
variable (h : H.Strong c t) (hx : SP X) (hd : SmoothOfRelativeDimension d X.π)
include h hx hd

lemma corr_graph (f : X ⟶ X) :
    corrAct t (H.emb c (pair f (𝟙 X)) d) = H.pullTotal f := by
  have hi := isClosedImmersion_pair_right f (𝟙 X)
  have hp := hx.prod hx
  refine LinearMap.ext fun x => ?_
  rw [corrAct_apply, ← (H.deg_emb c _ d).comm (by simp),
    h.core.emb_push hp hx (dim_prod hd hd) hd, ← h.push_pull h.toLaw hx hp,
    one_mul, h.pullTotal_pull hx hp hx, pair_fst, ← LinearMap.comp_apply,
    ← h.push_comp h.toLaw hx hp hx, pair_snd, h.push_id h.toLaw hx]
  rfl

end Strong

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open SFT Limits

universe u

theorem FixedPointThm.assemblyStep [Transverse] [ChernIdentities.{u}] [CycleIntersection] :
    FixedPointThm.{u} where
  trace {k E} _ _ _ _ {H c t} h {X} hx {d} hd f hf := by
    have : X.X.IsSeparated := by
      constructor
      rw [← terminal.comp_from X.π]
      infer_instance
    let i := equalizer.ι f.hom (𝟙 X.X)
    have : IsSFT i := isSFT_of_finite _
    let Z : SchFT k := ⟨_,i ≫ X.π⟩
    let j : Z ⟶ X := ⟨i,rfl⟩
    have : Etale Z.π := hf
    have dz : SmoothOfRelativeDimension 0 Z.π := by infer_instance
    have : IsClosedImmersion j.hom := inferInstanceAs (IsClosedImmersion i)
    have sq : IsPullback j.hom j.hom (pair f (𝟙 X)).hom (dbl X).hom := by
      refine dbl_square j j f (𝟙 X) (SFT.Hom.ext ?_) (Category.comp_id _) ?_
      · simpa [j,i] using equalizer.condition f.hom (𝟙 X.X)
      · intro T a ha
        let b := equalizer.lift a.hom (congrArg SFT.Hom.hom ha)
        have e : b ≫ i = a.hom := equalizer.lift_ι ..
        refine ⟨⟨b,?_⟩, SFT.Hom.ext e⟩
        change b ≫ i ≫ X.π = T.π
        rw [← Category.assoc, e, a.over]
    have := dbl_closed X
    have := isClosedImmersion_pair_right f (𝟙 X)
    have e := h.lefschetz hx hd (H.emb c (pair f (𝟙 X)) d)
    rw [h.corr_graph hx hd,
      h.pull_transverse (hx.prod hx) hx (dim_prod hd hd) hd hd dz _ _ _ _ sq.flip,
      h.core.trace_dim_zero hx hd dz] at e
    have k' (i : ℤ) : H.proj X i ∘ₗ H.pullTotal f ∘ₗ H.incl X i = H.pull f i :=
      LinearMap.ext fun _ => by simp
    simpa only [k'] using e

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
