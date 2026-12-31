module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Drain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Annex

/-!
Parlors have drains
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}
variable {ι : Type} [Fintype ι] {g : Gallery D} {V : Voice D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {P : Parlor g V ι E L}

variable [SurfaceTheorem]

namespace Parlor
variable (P)

lemma view_le {b : Book g ι m} {i : m.Emb n} (hi : D.At i b.X) {T U}
    (ht : D.Formula T) (hu : D.Formula U) (e : T _ i ≤ U _ i) :
    P.view b T ≤ P.view b U := by
  apply inf_eq_left.mp
  apply eq_of_le_of_rk_ge inf_le_left
  rw [← P.inf, P.rk_view b ht, P.rk_view b (ht.inf hu),
    hi.weight b.legal ht, hi.weight b.legal (ht.inf hu)]
  simp only [Rule.weight, Pi.inf_apply, inf_eq_left.mpr e, le_refl]

lemma view_eq {b : Book g ι m} {i : m.Emb n} (hi : D.At i b.X) {T U}
    (ht : D.Formula T) (hu : D.Formula U) (e : T _ i = U _ i) :
    P.view b T = P.view b U :=
  le_antisymm (P.view_le hi ht hu e.le) (P.view_le hi hu ht e.ge)

lemma drain [PriceTheorem] [Nonempty ι] (v : V.Audible) (b : Book g ι m)
    (hF : 0 < len N F) : Nonempty (Drain P b F) := by
  obtain ⟨C⟩ := crate D hF
  obtain ⟨_,_,⟨s⟩⟩ := C.stack
  obtain ⟨a,h⟩ := b.annex s C.legal
  classical
  choose! f good run using fun T (ht : D.Formula T) => C.mount (m := m) (E := E) ht
  obtain ⟨_,i,hi⟩ := b.legal.exists_at
  have l := hi.pair C.here
  rw [← h.X] at l
  refine ⟨⟨P.view a ∘ f, hF, ?_, ?_, ?_, ?_⟩⟩
  · intro T ht
    refine ⟨_,a,_,good T ht,rfl, fun Z hz => ?_⟩
    obtain ⟨_,k,hk⟩ := hz.exists_at
    rw [h.swing, (hk.pair C.here).weight (hz.pair C.legal) (good _ ht), hk.weight hz ht,
      Rule.weight, run T ht]
    exact Spool.normalize C.here.green (C.P.rk_hang ..)
  · intro T U ht hu
    simp only [Function.comp_apply, ← P.inf]
    apply P.view_eq l (good _ (ht.inf hu)) ((good _ ht).inf (good _ hu))
    simp only [run _ (ht.inf hu), Pi.inf_apply, run T ht, run U hu, Spool.hang_inf]
  · intro T ht
    rw [← P.extend h.into]
    apply P.view_eq l (good _ (ht.amplify _)) (ht.extend _)
    rw [run _ (ht.amplify _), Rule.extend, Machine.Emb.left_pair,
      (ht.structural D.scene D.badge).pair, Rule.amplify, Spool.hang_wing]
  · intro x φ lic t J ht
    have uses : (J.refMap f).Uses D.Formula :=
      (CutTilt.uses_refMap ..).mpr (ht.mono good)
    rw [CutTilt.refMap_comp, lic.price a t _ uses, h.X, h.aim, fromRows_mul, Matrix.zero_mul]
    apply C.P.price b.legal C.legal C.here v _ _ _ _ ht uses
    intro n k
    rw [← CutTilt.refMap_comp]
    exact List.map_congr_left fun p hp => congrArg _ (run p.2 (ht p hp) k)

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
