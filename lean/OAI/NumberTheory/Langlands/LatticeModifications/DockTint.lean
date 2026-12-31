module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Row
import OAI.NumberTheory.Langlands.LatticeModifications.LensLimits
import OAI.NumberTheory.Langlands.AF.ScalesBasic

import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Dock: tints and defects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp

open scoped Ac
open Filter
open Supply
open scoped Topology

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {H : I → Heart}
  {C : Ac.{0}} [Abel C] {E : AF C (step U H).C}
  {X Y : C} {R S : ∀ i, (H i).C}
  {x : Clasp E X R} {y : Clasp E Y S}
  {s s' : Sb X} {t t' : ∀ i, Sb (R i)}

lemma Tints.infOp (hs : x.Tints s t) (hs' : x.Tints s' t') (he : E.Exact) :
    x.Tints (s ⊓ s') (fun i => t i ⊓ t' i) := by
  rw [Tints, he.sub_inf, x.iso.hom_monic.push_inf, hs, hs', ULPlan.sub_inf]

lemma Tints.pullOp {f : Mor Y X} {g : ∀ i, Mor (S i) (R i)}
    (hs : x.Tints s t) (hf : y.Rel x f g) (he : E.Exact) :
    y.Tints (f.pull s) (fun i => (g i).pull (t i)) := by
  rw [Tints, he.sub_pull, (plan U H).sub_pull y.obj x.obj, ← hs,
    y.iso.push_eq_pull, x.iso.push_eq_pull, ← Mor.seq_pull, ← Mor.seq_pull]
  change _ = (y.map x g ≫ₐ _).pull _
  rw [hf, lift, Mor.seq_assoc, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

variable [Measured C] {r : ℝ}

lemma Tints.sbLimit (hs : x.Tints s t) (he : E.Scales r) :
    Tendsto (fun i => (len _).sb (t i)) U.f (𝓝 (r * (len _).sb s)) := by
  rw [← he.sb_mul, ← Length.sb_push_monic _ x.iso.hom_monic, hs]
  exact (U.ranked_transfers (fun i => (H i).C)).sb x.obj t

omit [Serre.Available] in
private lemma defect (s t : Sb X) :
    len _ (s.defect t) = (len _).sb s - (len _).sb (s ⊓ t) := by
  have h := (len _).sb_push_add t.proj s
  rw [Sb.ker_proj] at h
  exact eq_sub_of_add_eq h

lemma Tints.defectLimit (hs : x.Tints s t) (hs' : x.Tints s' t') (he : E.Scales r) :
    Tendsto (fun i => len _ ((t i).defect (t' i))) U.f (𝓝 (r * len _ (s.defect s'))) := by
  simp only [defect, mul_sub]
  exact (hs.sbLimit he).sub ((hs.infOp hs' he.exact).sbLimit he)

end OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter
open scoped Ac Topology

namespace Lamp

def Polished {B : Bench} (p : Lamp B) :=
  p.Good ∧ (∀ X, p.τ.app X = 0) ∧ p.unit = 1

variable {B : Bench} {p : Lamp B}

lemma Polished.price (h : p.Polished) (X : p.C) : p.ν X = len _ X / p.eye.scale := by
  have price (Y : p.C) : p.ν Y = p.factor * len _ Y := by
    have v := (len _).sb_add_quot (⊥ : Sb Y)
    rw [Length.sb_bot, zero_add] at v
    rw [ν, deep, h.2.1, Mor.range_zero, v]
  have v := h.2.2
  rw [unit, price, p.eye.len_eval, B.rank_unit, mul_one] at v
  rw [price, eq_div_iff p.eye.scale_pos.ne', mul_right_comm, v, one_mul]

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  {B' : I → Bench} {q : ∀ i, Lamp (B' i)}

lemma νLimit (L : Lens p.eye U (fun i => (q i).eye)) (hp : p.Polished)
    (hq : ∀ᶠ i in U.f, (q i).Polished) {X : p.C} {Y : ∀ i, (q i).C}
    (h : Tendsto (fun i => len _ (Y i)) U.f (𝓝 (L.r * len _ X))) :
    Tendsto (fun i => (q i).ν (Y i)) U.f (𝓝 (p.ν X)) := by
  rw [hp.price, ← mul_div_mul_left _ _ L.r_pos.ne']
  apply (h.div L.tendsto_scale (mul_pos L.r_pos p.eye.scale_pos).ne').congr'
  exact hq.mono fun i hi => (hi.price _).symm
