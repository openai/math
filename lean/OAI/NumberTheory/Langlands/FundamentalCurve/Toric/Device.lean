module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Fleet.FleetOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSShift
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Equivariance of devices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R]
open scoped BigOperators
open Link

namespace Device

variable (d : Device R rel)

lemma put_free (X : Fleet rel A) : (d.put X).Free :=
  d.law.free A.alive X.allowed

lemma put_mean [Fintype ι] (X : Fleet rel A) :
    (d.put X).mean = 𝔼 i, (X i).mean := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  exact d.law.mean A.alive X.allowed

lemma natural {X : Fleet rel A} {Y : Fleet rel B}
    {g : Mor A.b.gen B.b.gen} (hg : A.b.Integral B.b g)
    (s : ℝ) (h : ∀ i t, g.push ((X i).s.ge t) ≤ (Y i).s.ge (t+s)) (t : ℝ) :
    (aid d.aux.b.gen ⊗ₐ g).push ((d.put X).s.ge t) ≤ (d.put Y).s.ge (t+s) :=
  d.law.natural s A.alive B.alive X.allowed Y.allowed hg h t

lemma shifted {X Y : Fleet rel A}
    (s : ℝ) (h : ∀ i t, (X i).s.ge t ≤ (Y i).s.ge (t+s)) (t : ℝ) :
    (d.put X).s.ge t ≤ (d.put Y).s.ge (t+s) := by
  have z := d.natural (X:=X) (Y:=Y) A.b.integral_aid s
    (fun i t => by rw [Mor.aid_push]; exact h i t) t
  rwa [tMap_aid, Mor.aid_push] at z

lemma put_mono {X Y : Fleet rel A} (h : ∀ i, X i ≤ Y i) :
    d.put X ≤ d.put Y := by
  intro t
  simpa using d.shifted (X:=X) (Y:=Y) 0 (fun i t => by rw [add_zero]; exact h i t) t

lemma put_addConst (X : Fleet rel A) (s : ℝ) :
    d.put (X.addConst s) = (d.put X).addConst s := by
  apply BS.ext; ext t : 2
  rw [BS.ge_addConst]
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact d.shifted _ (fun i t => by
      rw [Fleet.addConst_apply, BS.ge_addConst, sub_eq_add_neg]) _
  · have h := d.shifted (X:=X) (Y:=X.addConst s) s (fun i t => by
      rw [Fleet.addConst_apply, BS.ge_addConst, add_sub_cancel_right]) (t-s)
    rwa [sub_add_cancel] at h

lemma mv_put (X : Fleet rel A) (e : Link A B) :
    (d.put X).mv (e.before d.aux) = d.put (X.mv e) := by
  let Y := X.mv e
  apply le_antisymm
  · intro t
    have h := d.natural (X:=X) (Y:=Y) e.fits.hom 0 (fun i t => by
      rw [add_zero]; exact le_rfl) t
    rw [add_zero] at h
    exact h
  · intro t
    have h := d.natural (X:=Y) (Y:=X) e.fits.inv 0 (fun i t => by
      rw [add_zero]
      change ((X i).mv e |>.mv e.symm).s.ge t ≤ _
      rw [BS.mv_symm]) t
    rw [add_zero] at h
    let g := (e.before d.aux).iso
    change g.inv.push _ ≤ _ at h
    have k := g.hom.push_mono h
    rwa [← Mor.seq_push, g.inv_hom, Mor.aid_push] at k

lemma widen (X : Fleet rel A) (B : Reg R) :
    d.put (X.tensor (0 : Fleet rel B)) =
      ((d.put X) ⊗ₛ (0 : BS B)).mv (assoc ..) := by
  have h : (X.tensor (0 : Fleet rel B)).raw = (fun i => (X.raw i).cyl B.b.gen) := by
    funext i
    exact BS.tensor_zero_s (X i) B
  apply BS.ext; ext t : 2
  rw [BS.mv_s, IsoA.ge_score, BS.tensor_zero_s]
  change (d.b.put (A.b.tensor B.b) _).ge _ = _
  rw [h]
  exact d.law.widen A.alive B.alive X.allowed _
end Device
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
