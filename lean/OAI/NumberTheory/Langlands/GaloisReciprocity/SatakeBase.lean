module

import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.ParamRoots

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1Ext
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! # Satake uniqueness and weight comparison -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

open HasTime

namespace SatakeBase

lemma right_unique [LocSM1 K] (hP : Satake ι X P) (hQ : Satake ι X Q) :
    P = Q := by
  apply LocSM1.ext
  apply degreeOne_le_cofinite
  filter_upwards [hP,hQ] with v hv hv'
  exact hv.trans hv'.symm

lemma char_eq [PNT.FrobeniusDensity] (hX : Satake ι X P) (hY : Satake ι Y P)
    (hcX : X.IsContinuous) (hcY : Y.IsContinuous) :
    X.char = Y.char := by
  have h : ∀ᶠ v in degreeOne F, X.gFrobTrace v = Y.gFrobTrace v := by
    apply degreeOne_le_cofinite
    filter_upwards [hX.trace,hY.trace] with v hv hv'
    exact ι.injective (hv.symm.trans hv')
  have hd := PNT.FrobeniusDensity.dense_geometric
    (s := {v | X.gFrobTrace v = Y.gFrobTrace v}) h
  funext g
  refine closure_minimal ?_ (isClosed_eq hcX.continuous_char hcY.continuous_char) (hd g)
  rintro _ ⟨v, hv, g, rfl⟩
  rw [Set.mem_ofPred,FRep.char_conj,FRep.char_conj]; exact hv

variable [LocCompatible K]

variable (K e) in
lemma time_aFrob (v : FinPlace F) : time (aFrob K e v) = Real.log v.q := by
  change Multiplicative.toAdd (aFrob ..).fst = _
  rw [aFrob,LocCompatible.time_fin,LocalWeil.ntime_apply_na,← LocalWeil.deg_eq,
    WeilDegree.deg_frob,FinPlace.resCard_comp]
  simp

variable (K e) in
lemma time_gFrob (v : FinPlace F) : time (gFrob K e v) = -Real.log v.q := by
  rw [gFrob,time_inv,time_aFrob]


lemma hasWeight_iff_gFrob (P : Param (ZF K e)) (w : ℤ) (v : FinPlace F) :
    P.HasWeight w ↔ ∀ z ∈ P.gFrobRoots v, ‖z‖ = (v.q : ℝ) ^ ((w : ℝ) / 2) := by
  have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have ht : time (gFrob K e v) ≠ 0 := by
    rw [time_gFrob]
    exact neg_ne_zero.mpr (Real.log_pos hq).ne'
  rw [Param.HasWeight,Param.gFrobRoots,Param.unitary_twist_iff _ _ ht,time_gFrob]
  simp [Real.rpow_def_of_pos (lt_trans zero_lt_one hq), mul_comm]

lemma hasWeight_iff (h : Satake ι X P) (w : ℤ) :
    P.HasWeight w ↔ X.HasWeight ι w := by
  constructor
  · intro hw
    filter_upwards [h] with v hv z hz
    exact (hasWeight_iff_gFrob _ _ v).mp hw _ (hv ▸ Multiset.mem_map.mpr ⟨z,hz,rfl⟩)
  · intro hw
    obtain ⟨v,hv,hz⟩ := (Eventually.and h hw).exists
    rw [hasWeight_iff_gFrob _ _ v,hv]
    simpa using hz


lemma tate (h : Satake ι X P) (n : ℤ)
    (hc : ∀ᶠ v : FinPlace F in cofinite, cycloPow F p n v.aFrob = (v.q : QpBar p)^n) :
    Satake ι (X.tate n) (P.twist n) := by
  apply Satake.of_arithmetic
  filter_upwards [h.arithmetic,hc] with v hv hv'
  have hq : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
  rw [Param.roots_twist,FRep.tate,FRep.aFrobRoots,hv,FRep.roots_twist,hv',time_aFrob,
    Complex.exp_int_mul,← Complex.ofReal_exp,Real.exp_log hq]
  simp [FRep.aFrobRoots]

end SatakeBase
end OAI.NumberTheory.Langlands.GaloisReciprocity
