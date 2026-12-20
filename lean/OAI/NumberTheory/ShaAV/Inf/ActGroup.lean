module

public import OAI.NumberTheory.ShaAV.Inf.Group
public import OAI.NumberTheory.ShaAV.Inf.ActEval
public import OAI.NumberTheory.ShaAV.AV.Act

/-!
# Galois action and rationality for group operations on arcs
-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

open OAI.NumberTheory.ShaFiniteness

variable {σ : Type*} {K : Amb} {g : AutC}

section Product

variable {X Y : PV} {p : X.Arc σ} {q : Y.Arc σ}

lemma push_act (hx : X.Stable g) (hy : Y.Stable g) {φ ψ : X → Y}
    (h : ∀ x, ψ (X.act g x) = Y.act g (φ x))
    (hφ : X.Reg Y φ) (hψ : X.Reg Y ψ) (p : X.Arc σ) :
    (p.push hφ).act g = (p.act g).push hψ := by
  apply act_eq
  intro i
  rw [push_coord, push_coord, act_base p hx, h, hy.lead_act]
  apply act_eval p hx
  intro x
  rw [h, PV.aff, PV.aff, hy.coord_act, hy.coord_act, map_div₀]

lemma pair_act (hx : X.Stable g) (hy : Y.Stable g) (p : X.Arc σ) (q : Y.Arc σ) :
    (p.pair q).act g = (p.act g).pair (q.act g) := by
  apply act_eq
  intro ij
  obtain ⟨⟨i,j⟩,rfl⟩ := (toLex (α := X.ι × Y.ι)).surjective ij
  rw [pair_coord, pair_coord, act_coord _ hx, act_coord _ hy, map_mul]

lemma Rat.pair (hp : p.Rat K) (hq : q.Rat K) : (p.pair q).Rat K := by
  intro ij
  obtain ⟨⟨i,j⟩,rfl⟩ := (toLex (α := X.ι × Y.ι)).surjective ij
  exact coeff_mem_iff_fixed.mpr fun g hg => by
    rw [pair_coord, map_mul, coeff_mem_iff_fixed.mp (hp i) g hg,
      coeff_mem_iff_fixed.mp (hq j) g hg]

end Product

variable {X : AV}

lemma zero_act (hg : X.Stable g) : (0 : X.Arc σ).act g = 0 := by
  rw [← lift_zero, lift_act hg.toStable, hg.act_zero]

lemma add_act (hg : X.Stable g) (p q : X.Arc σ) :
    (p + q).act g = p.act g + q.act g := by
  rw [add_eq, add_eq, ← pair_act hg.toStable hg.toStable]
  exact push_act (hg.prod hg.toStable) hg.toStable
    (fun z => by rw [hg.act_prod hg.toStable, hg.act_add]) _ _ _

/-- Conjugation as an additive map. -/
def _root_.SAV.AV.Stable.arcAct (hg : X.Stable g) : X.Arc σ →+ X.Arc σ :=
  ⟨⟨fun p => p.act g, zero_act hg⟩, add_act hg⟩

@[simp] lemma arcAct_apply (hg : X.Stable g) (p : X.Arc σ) :
    hg.arcAct p = p.act g := rfl

lemma neg_act (hg : X.Stable g) (p : X.Arc σ) :
    (-p).act g = -(p.act g) := map_neg hg.arcAct _

lemma sub_act (hg : X.Stable g) (p q : X.Arc σ) :
    (p - q).act g = p.act g - q.act g := map_sub hg.arcAct _ _

lemma nsmul_act (hg : X.Stable g) (n : ℕ) (p : X.Arc σ) :
    (n • p).act g = n • p.act g := map_nsmul hg.arcAct n _

lemma zsmul_act (hg : X.Stable g) (n : ℤ) (p : X.Arc σ) :
    (n • p).act g = n • p.act g := map_zsmul hg.arcAct n _

lemma rat_zero (h : X.Defined K) : (0 : X.Arc σ).Rat K := rat_lift h.rat_zero

variable {p q : X.Arc σ}

lemma Rat.add (hp : p.Rat K) (hq : q.Rat K) (h : X.Defined K) : (p + q).Rat K :=
  (rat_iff h.pv).mpr fun _ hg => by rw [add_act (h hg), hp.act hg, hq.act hg]

lemma Rat.neg (hp : p.Rat K) (h : X.Defined K) : (-p).Rat K :=
  (rat_iff h.pv).mpr fun _ hg => by rw [neg_act (h hg), hp.act hg]

lemma Rat.sub (hp : p.Rat K) (hq : q.Rat K) (h : X.Defined K) : (p - q).Rat K :=
  (rat_iff h.pv).mpr fun _ hg => by rw [sub_act (h hg), hp.act hg, hq.act hg]

lemma Rat.nsmul (hp : p.Rat K) (n : ℕ) (h : X.Defined K) : (n • p).Rat K :=
  (rat_iff h.pv).mpr fun _ hg => by rw [nsmul_act (h hg), hp.act hg]

lemma Rat.zsmul (hp : p.Rat K) (n : ℤ) (h : X.Defined K) : (n • p).Rat K :=
  (rat_iff h.pv).mpr fun _ hg => by rw [zsmul_act (h hg), hp.act hg]

end SAV.PV.Inf
