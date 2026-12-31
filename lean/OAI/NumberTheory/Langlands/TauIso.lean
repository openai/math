module

public import OAI.NumberTheory.Langlands.Tau
public import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Tactic.Linarith

/-!
# Invertible central parameters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- The central parameters are invertible. -/
class TauInvertible (C : Ac) [Tau C] : Prop where
  tau_isIso (t : ℝ) (X : C) : (tau t X).IsIso

export TauInvertible (tau_isIso)

variable {C D : Ac} [Tau C] [TauInvertible C] {X Y : C} {t : ℝ}

/-- Action at arbitrary real depth. -/
def tauIso (t : ℝ) (X : C) : IsoA X X :=
  if 0 ≤ t then (tau_isIso t X).iso else (tau_isIso (-t) X).iso.symm

theorem tauIso_hom (ht : 0 ≤ t) (X : C) : (tauIso t X).hom = tau t X := by
  rw [tauIso, ite_eq_left ht]; rfl

@[simp] theorem tauIso_zero (X : C) : tauIso 0 X = .refl _ :=
  IsoA.ext ((tauIso_hom le_rfl X).trans (tau_zero X))

theorem tauIso_inv (ht : t ≤ 0) (X : C) : (tauIso t X).inv = tau (-t) X := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  rw [tauIso, ite_eq_right ht.not_ge]; rfl

theorem tauIso_neg (t : ℝ) (X : C) : tauIso (-t) X = (tauIso t X).symm := by
  rcases le_total t 0 with h|h
  · exact IsoA.ext (by rw [tauIso_hom (neg_nonneg.mpr h), IsoA.symm_hom, tauIso_inv h])
  rw [← IsoA.symm_symm (tauIso (-t) X)]
  exact congrArg IsoA.symm (IsoA.ext (by
    rw [tauIso_hom h, IsoA.symm_hom, tauIso_inv (by simpa), neg_neg]))

theorem tau_back_tower {s t : ℝ} (hs : 0 ≤ s) (hst : 0 ≤ s + t) (X : C) :
    tau s X ≫ₐ (tauIso t X).hom = tau (s + t) X := by
  rcases le_total 0 t with h|h
  · rw [tauIso_hom h, tau_add hs h]
  rw [IsoA.seq_hom_eq_iff, tauIso_inv h, ← tau_add hst (neg_nonneg.mpr h), add_neg_cancel_right]

theorem tauIso_add (s t : ℝ) (X : C) :
    tauIso (s + t) X = (tauIso s X).trans (tauIso t X) := by
  let u := max (max 0 (-s)) (-(s+t))
  have hu : 0 ≤ u := (le_max_left ..).trans (le_max_left ..)
  have hs : -s ≤ u := (le_max_right ..).trans (le_max_left ..)
  have ht : -(s+t) ≤ u := le_max_right ..
  apply IsoA.ext
  apply (tau_isIso u X).cancel_left.mp
  rw [tau_back_tower hu (by linarith), IsoA.trans_hom, ← Mor.seq_assoc,
    tau_back_tower hu (by linarith), tau_back_tower (by linarith) (by linarith), add_assoc]

theorem tauIso_nat (t : ℝ) (f : Mor X Y) :
    (tauIso t X).hom ≫ₐ f = f ≫ₐ (tauIso t Y).hom := by
  rcases le_total 0 t with h|h
  · rw [tauIso_hom h, tauIso_hom h, tau_nat]
  rw [IsoA.hom_seq_eq_iff, ← Mor.seq_assoc]
  have k : (tauIso t X).inv ≫ₐ f = f ≫ₐ (tauIso t Y).inv := by
    rw [tauIso_inv h, tauIso_inv h, tau_nat]
  rw [k, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

theorem tauIso_inv_nat (t : ℝ) (f : Mor X Y) :
    (tauIso t X).inv ≫ₐ f = f ≫ₐ (tauIso t Y).inv := by
  simpa only [tauIso_neg, IsoA.symm_hom] using tauIso_nat (-t) f

theorem AF.map_tauIso [Tau D] [TauInvertible D] (F : AF C D)
    (h : ∀ t, 0 ≤ t → F.map (tau t X) = tau t (F X)) (t : ℝ) :
    F.map (tauIso t X).hom = (tauIso t (F X)).hom := by
  rcases le_total 0 t with ht|ht
  · rw [tauIso_hom ht, tauIso_hom ht, h _ ht]
  have k : F.map (tauIso t X).inv = (tauIso t (F X)).inv := by
    rw [tauIso_inv ht, tauIso_inv ht, h _ (neg_nonneg.mpr ht)]
  apply (tauIso t (F X)).inv_isIso.cancel_right.mp
  rw [IsoA.hom_inv, ← k, ← AF.map_seq, IsoA.hom_inv, AF.map_aid]

end OAI.NumberTheory.Langlands
