module

public import OAI.NumberTheory.Langlands.WireSys.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UniqueContinuous

/-!
# Coherence calculus for lifts

* Identity and composites of (scaled) lifts are such.
* When source is a resolution, two scaled lifts of the same map are
  based-isomorphic. All based isomorphisms here are unique
  (`BasedTMap.subsingleton_iso`).
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S T U : WireSys C}
  {M : S.ArithModel} {N : T.ArithModel} {P : U.ArithModel} {f : S.Emb T} {g : T.Emb U}
  {m : BasedTMap M.F N.F} {n : BasedTMap N.F P.F}

theorem Lifts.seq (hm : M.Lifts N f m) (hn : N.Lifts P g n) :
    M.Lifts P (g.comp f) (m.seq n) := by
  intro X p
  exact (m.seq_cut n.toBasedAddMap _).trans ((congrArg n.cut (hm p)).trans (hn _))

theorem Lifts.scaled {i : BasedMap M.F N.F} (hi : M.Lifts N f i.toBasedTMap) :
    M.ScaledLift N f i.toBasedTMap :=
  ⟨hi, 1, one_pos, fun X => (i.deg_eq X).trans (by simp)⟩

theorem scaledLift_id (M : S.ArithModel) :
    M.ScaledLift M (.id S) (.id M.F) :=
  Lifts.scaled (i := .id M.F) fun _ _ => BasedAddMap.id_cut _ _

theorem ScaledLift.seq (hm : M.ScaledLift N f m) (hn : N.ScaledLift P g n) :
    M.ScaledLift P (g.comp f) (m.seq n) := by
  obtain ⟨hm,a,ha,h⟩ := hm
  obtain ⟨hn,b,hb,k⟩ := hn
  refine ⟨hm.seq hn, b * a, mul_pos hb ha, fun X => (k (m.c X)).trans ?_⟩
  rw [h, zero_mul, zero_mul, add_zero, add_zero, add_zero, mul_assoc]

theorem ScaledLift.continuousForms (h : M.ScaledLift N f m) : m.ContinuousForms := by
  obtain ⟨_,_,k⟩ := h.2
  exact k.continuousForms

namespace Resolution.Valid

variable {H : M.Resolution} {c : Bool}

theorem scaledLift_realize (v : H.Valid c) :
    H.ScaledLift M (.id S) H.realize.toBasedTMap :=
  Lifts.scaled fun _ p => v.realize_cut p

theorem iso [BasedUniqueAPI] (v : H.Valid c) {i j : BasedTMap H.F N.F}
    (hi : H.ScaledLift N f i) (hj : H.ScaledLift N f j) :
    Nonempty (i.Iso j) := by
  refine (i.nonempty_iso_iff j v.generates (fun _ => hi.continuousForms)
    (fun _ => hj.continuousForms)).mpr ?_
  intro X p
  obtain ⟨q,rfl⟩ := v.full p
  exact (hi.1 q).trans (hj.1 q).symm

end Resolution.Valid
end OAI.NumberTheory.Langlands.WireSys.ArithModel
