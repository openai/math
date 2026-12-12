module

public import Mathlib.GroupTheory.Torsion
public import OAI.NumberTheory.Transcendence.Geo.Topos.Rpush
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.ZMod

/-! Torsion complexes. -/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {m n : ℕ}

namespace Cx

@[expose] def KilledBy (A : Cx) (n : ℕ) : Prop := n • (Hom.id A) = 0

variable {A : Cx}

lemma killedBy_iff : A.KilledBy n ↔ ∀ i (x : A.E i), n • x = 0 := by
  constructor
  · exact fun h _ x => Hom.congr_f h x
  · exact fun h => Hom.ext h


lemma KilledBy.eq (h : A.KilledBy n) (i) (x : A.E i) : n • x = 0 :=
  killedBy_iff.mp h i x

lemma KilledBy.of_dvd (h : A.KilledBy n) (hd : n ∣ m) : A.KilledBy m := by
  obtain ⟨k,rfl⟩ := hd
  unfold KilledBy at *
  rw [mul_comm, mul_smul, h, smul_zero]

@[implicit_reducible] def KilledBy.scalar (h : A.KilledBy n) : A.Scalar (ZMod n) := by
  letI inst i := AddCommGroup.zmodModule (h.eq i)
  exact { d_smul := fun _ => ZMod.map_smul _ }

lemma KilledBy.of_module [∀ i, Module (ZMod n) (A.E i)] : A.KilledBy n := by
  refine killedBy_iff.mpr fun i x => ?_
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

lemma KilledBy.of_scalar [A.Scalar (ZMod n)] : A.KilledBy n := .of_module

lemma Hom.linear_zmod {B : Cx} [A.Scalar (ZMod n)] [B.Scalar (ZMod n)] (f : A ⟶ₖ B) :
    f.Linear (ZMod n) := fun _ => ZMod.map_smul _

end Cx

namespace CxSh

@[expose] def KilledBy (A : CxSh S) (n : ℕ) : Prop := n • (Hom.id A) = 0

variable {A : CxSh S}

lemma killedBy_iff : A.KilledBy n ↔ ∀ p, (A.stalk p).KilledBy n :=
  ⟨fun h p => congrArg (fun f : A.Hom A => f.app p) h, fun h => Hom.ext h⟩

lemma KilledBy.stalk (h : A.KilledBy n) (p) : (A.stalk p).KilledBy n :=
  killedBy_iff.mp h p

lemma KilledBy.of_dvd (h : A.KilledBy n) (hd : n ∣ m) : A.KilledBy m :=
  killedBy_iff.mpr fun p => (h.stalk p).of_dvd hd

@[implicit_reducible] def KilledBy.scalar (h : A.KilledBy n) : A.Scalar (ZMod n) := by
  letI inst p := (h.stalk p).scalar
  refine { map := fun i r => ?_ }
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective r
  simp only [Int.cast_smul_eq_zsmul]
  exact Sheets.map_scalar _ _

lemma KilledBy.of_scalar [A.Scalar (ZMod n)] : A.KilledBy n :=
  killedBy_iff.mpr fun _ => .of_scalar

lemma Arrow.linear_zmod {B : CxSh T} [A.Scalar (ZMod n)] [B.Scalar (ZMod n)] (u : A.Arrow B) :
    u.Linear (ZMod n) := fun _ => Cx.Hom.linear_zmod _

lemma Hom.linear_zmod {B : CxSh S} [A.Scalar (ZMod n)] [B.Scalar (ZMod n)] (u : A.Hom B) :
    u.Linear (ZMod n) := fun _ => Cx.Hom.linear_zmod _

lemma KilledBy.pull (h : A.KilledBy n) (f : Geom T S) : (f.pullCx A).KilledBy n :=
  killedBy_iff.mpr fun p => h.stalk (f p)

lemma KilledBy.push (h : A.KilledBy n) (f : Geom S T) : (f.pushCx A).KilledBy n := by
  let := h.scalar
  exact .of_scalar

lemma KilledBy.god (h : A.KilledBy n) : A.god.KilledBy n := by
  let := h.scalar
  exact .of_scalar

lemma KilledBy.Rpush (h : A.KilledBy n) (f : Geom S T) : (f.Rpush A).KilledBy n :=
  h.god.push f

lemma KilledBy.sectionCx (h : A.KilledBy n) (U : Sh S) : (A.sectionCx U).KilledBy n := by
  let := h.scalar
  exact .of_scalar

end CxSh

lemma Cx.KilledBy.const {A : Cx} (h : A.KilledBy n) (S : Site) :
    (CxSh.const S A).KilledBy n :=
  CxSh.killedBy_iff.mpr fun _ => h

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence

/-- Termwise torsion. -/
@[expose] def Cx.IsTorsion (A : Cx) : Prop := ∀ i, IsAddTorsion (A.E i)

lemma Cx.KilledBy.isTorsion {A : Cx} {n : ℕ} (h : A.KilledBy n) (hn : 0 < n) :
    A.IsTorsion := fun i x => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, h.eq i x⟩

variable {S : Site}

/-- Termwise torsion (stalkwise). -/
@[expose] def CxSh.IsTorsion (A : CxSh S) : Prop := ∀ p, (A.stalk p).IsTorsion

lemma CxSh.KilledBy.isTorsion {A : CxSh S} {n : ℕ} (h : A.KilledBy n) (hn : 0 < n) :
    A.IsTorsion := fun p => (h.stalk p).isTorsion hn

lemma Cx.IsTorsion.const {A : Cx} (h : A.IsTorsion) (S : Site) :
    (CxSh.const S A).IsTorsion := fun _ => h

end OAI.NumberTheory.Transcendence
