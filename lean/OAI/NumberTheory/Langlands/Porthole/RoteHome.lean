module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.TFun.Coeff
import OAI.NumberTheory.Langlands.ActionA.InternalBasic

/-! # Externality gives rote -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Porthole
open Law
open scoped Ac

variable (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] [TensorMeasured A]

@[instance_reducible]
def home : Porthole (AF.id A) where
  ten := (WireSys.ofCategory A).ten
  W := 1
  pos := one_pos
  unit := len_tUnit A
  sz {x} P y := by
    rw [div_one]
    change _ = _ * len A y
    rw [← WireSys.mass_ofCategory]
    exact (WireSys.ofCategory A).len_cyl y P

lemma sys_home : (home A).sys = WireSys.ofCategory A := by
  dsimp only [sys, WireSys.ofCategory, RankPP.ofCategory, Length.toPP]
  rw [WireSys.mk.injEq]
  refine ⟨?_,HEq.rfl⟩
  congr
  funext x P
  exact div_one _

variable {A} {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    [PortCriterion]

lemma home_rote (r : TFun B A) (w : r.External) : (home A).active.Rote r := by
  intro x n f
  have h := PortCriterion.admissible ((r.external_iff).mp w) ⟨_,_,f⟩
  simp only [ActionA.law_mass] at h
  convert! h using 1
  funext q
  change _ = (len A).rk (∑ i, f i ⊗ₐ r.map (q.arr i))
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (home A).active.wr ((AF.id A).map (f i)) _ ≫ₐ _ = _
  rw [(home A).active.wr_passive (f i)]
  change f i ▷ₐ _ ≫ₐ _ ◁ₐ _ = _
  rw [← tMap_seq,Mor.seq_aid,Mor.aid_seq]

end OAI.NumberTheory.Langlands.Porthole
