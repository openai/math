module

public import OAI.NumberTheory.Langlands.ULPlan.TotalJump
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Find
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle.Rebate

import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! # Jumping from one stamp to another -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


open ULPlan

private lemma jump_push {A : Ac} [Abel A] {X Y : A} {S : Sb X} {T : Sb Y}
    (e : X = Y) (h : HEq S T) : (jump X Y).push S = T := by
  subst Y
  simpa using eq_of_heq h

section
variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {C : I → Ac}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]


lemma jumping {X Y : ∀ i, C i}
    {ok : (U.ranked C).ok X} {Z : (U.ranked C).cat} (f : Mor Z ((U.ranked C).obj X ok)) (ok' : (U.ranked C).ok Y)
    (e : ∀ᶠ i in U.f, X i = Y i)
    {S : ∀ i, Sb (X i)} {T : ∀ i, Sb (Y i)}
    (s : f.range = (U.ranked C).sub _ S)
    (h : ∀ᶠ i in U.f, HEq (S i) (T i)) :
    (((f ≫ₐ ((U.ranked C).totalIso X ok).inv) ≫ₐ (rankedJump e).hom) ≫ₐ
      ((U.ranked C).totalIso Y ok').hom).range = (U.ranked C).sub _ T := by
  have k := totalMap_hom (U.ranked C) _ _ ok ok' (fun _ => jump ..)
  rw [Mor.seq_assoc]
  erw [k,Mor.seq_assoc,← Mor.seq_assoc (IsoA.inv _),IsoA.inv_hom,Mor.aid_seq]
  rw [Mor.range_seq,s,← sub_push]
  exact sub_congr_ae _ _ ((e.and h).mono fun _ he => jump_push he.1 he.2)

end

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records} (v : Monocle t U F a m)
    {n : T.Records}
    {p : Sheet (x.machine m).N ℚ} (vp : Monocle.Val U F a m p)
    {q : Batch (x.machine n).N} (ok : Ok U n q)
    (e : ∀ᶠ i in U.f, (x.viewer m).obj p.box i = (x.viewer n).obj q i)

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false in
lemma jumped_fee
    {y : ℚ} (yaw : p.tag.yaw = y)
    {r : Receipts (x.machine m) p.box} (vr : Receipts.Valid U r)
    {P : Paint x n} {s : Receipts (x.machine n) q}
    (h : ∀ᶠ i in U.f, HEq (((t.duo F a m).hi y).claim r i) (P.claim s i)) :
    (((v.fee vp) ≫ₐ (rankedJump e).hom) ≫ₐ
      ((step x U).totalIso _ ok).hom).range = crumb ok P s :=
  jumping (v.ι vp) ok e (v.range vp yaw vr) h

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
