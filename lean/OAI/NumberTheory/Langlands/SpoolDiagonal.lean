module

public import OAI.NumberTheory.Langlands.UFrame.Spool
public import OAI.NumberTheory.Langlands.SpoolLength
public import OAI.NumberTheory.Langlands.UFrame.RepeatExact
import OAI.NumberTheory.Langlands.FunctorExt

/-!
# Diagonal of a spooled supply is specialization
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped Ac

private theorem extST {A D : Ac} [Tensor A] [Tensor D] {F G : TFun A D}
    (h : F.toSTFun = G.toSTFun) : F = G := by
  rcases F with ⟨F, u, l, r⟩
  rcases G with ⟨G, v, l', r'⟩
  change F = G at h
  subst G
  have e : u = v := (F.upgrade_unit_eq u (r _)).symm.trans (F.upgrade_unit_eq v (r' _))
  subst v
  rfl

namespace UFrame

open CategoryTheory.Langlands

universe u v w

variable {I : Type u} (U : UFrame I)
variable {C : Ac.{v}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]
variable {K : Ac.{w}} [Tensor K]
variable (e : Eval C) (S : SpoolData K) (F : TFun K (FB C))
variable (h : ∀ X, evlen e (win 1 (F X)) = S.mass X)
variable [Serre.Available.{max u v}] [LocalLimitsKit.{u, v}]

theorem lowSpool_diagonal :
    (U.spoolDiagonal S).seq (U.lowSpool e S F h) =
      F.seq (U.localTensor_repeatST (Measure.dirac e)).fbT := by
  let D := U.spoolDiagonal S
  let L := U.lowSpool e S F h
  refine extST (STFun.hext (fun _ => rfl) (fun _ => HEq.refl _) (fun X Y => ?_))
  apply heq_of_eq
  apply IsoA.ext
  let m := (L.mul (D X) (D Y)).hom
  change m ≫ₐ L.map (aid _) = aid _ ≫ₐ m
  rw [AF.map_aid, Mor.seq_aid, Mor.aid_seq]

end UFrame

end OAI.NumberTheory.Langlands
