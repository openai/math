module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Grades.Rules
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Match
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.WeightsInd
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Semisimple
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RankOne
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.GlobalOps

/-! # Strip operations via graded coefficients -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Grades

open Extensions

section
/-! ## Schur on the geometric side -/

open GlobalLanglandsGroup

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X : FRep (QpBar p) (AbsGal F)}

open Equiv (Perm)

lemma degree_zero {k : Type} [Field k] {G : Type*} [Group G] (X : FRep k G) :
    (X.schur (1 : Perm (Fin 0) → ℤ)).Iso 1 := by
  have h : (X.schurOp (1 : Perm (Fin 0) → ℤ)).range = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨x, ?_⟩
    change X.schurOp (1 : Perm (Fin 0) → ℤ) x = x
    rw [FRep.schurOp_apply, Fintype.sum_unique]
    rw [show (default : Perm (Fin 0)) = 1 from Subsingleton.elim _ _, map_one]
    rw [Pi.one_apply, one_smul]
    rfl
  rw [FRep.schur, h]
  exact (FRep.sub_top _).trans X.tensorPower_zero

variable {d : ℕ} (s : Perm (Fin d) → ℤ)

lemma weight_schur {w : ℤ} (h : X.HasWeight ι w) :
    (X.schur s).HasWeight ι (d * w) := by
  have H (n : ℕ) : (X.tensorPower n).HasWeight ι (n * w) := by
    induction n with
    | zero => simpa [X.tensorPower_zero.hasWeight_iff] using (FRep.hasWeight_one (F := F) (ι := ι))
    | succ n ih =>
      rw [(power_succ X n).hasWeight_iff, Nat.cast_succ, add_mul, one_mul]
      exact ih.tensor h
  exact (H d).of_embeds (X.schur_embeds s)

lemma geometric_schur [PeriodRings] [GeoAPI] (h : X.Geometric) :
    (X.schur s).Geometric :=
  h.tensorGenerated (schur_generated s _)

lemma satake_schur {P : Param (ZF K e)} (h : Satake ι X P) :
    Satake ι (X.schur s) (schur s P) := by
  unfold Satake Param.gFrobRoots FRep.gFrobRoots at *
  filter_upwards [h] with v hv
  have hp (n : ℕ) :
      P.char ((gFrob K e v)^n) = ι (X.char (v.gFrob^n)) := by
    rw [← Param.powerSum_roots, hv, Multiset.powerSum_map, FRep.powerSum_roots]
  apply Multiset.eq_of_all_powerSum_eq
  intro n
  rw [Param.powerSum_roots, Multiset.powerSum_map, FRep.powerSum_roots, char_schur, FRep.char_schur]
  let evalC := MvPolynomial.eval₂Hom (Rat.castHom ℂ)
    (fun i : ℕ => P.char (((gFrob K e v)^n) ^ i))
  let evalp := MvPolynomial.eval₂Hom (Rat.castHom (QpBar p))
    (fun i : ℕ => X.char ((v.gFrob^n) ^ i))
  have he : evalC = ι.toRingHom.comp evalp := by
    ext <;> simp [evalC, evalp, ← pow_mul, hp]
  exact DFunLike.congr_fun he _

end

open GlobalLanglandsGroup

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {X Y : FRep (QpBar p) (AbsGal F)}

section
/-! ## Existence, uniqueness and readout -/

variable [PeriodRings] {W U : Strip F}

lemma Connects.geom [GeoAPI] (h : Connects ι X W) : X.Geometric := by
  induction h with
  | single hg => exact hg
  | add _ _ ih ih' => exact ih.prod ih'
  | iso _ e ih => exact e.geometric_iff.mp ih

lemma Connects.ss (h : Connects ι X W) : X.Semisimple := by
  induction h with
  | single _ hs => exact hs
  | add _ _ ih ih' => exact ih.prod ih'
  | iso _ e ih => exact e.semisimple.mp ih

variable [LocalWDData] [IsobarReciprocity]

lemma Connects.rank (h : Connects ι X W) : (total W).rank = X.dim := by
  induction h with
  | single hg _ hw hm => simpa using (hm.spec hg hw).rank
  | add _ _ ih ih' => simp [total_add, ih, ih']
  | iso _ e ih => rw [ih, e.dim]

variable (ι) in
lemma exists_strip [GeoAPI] [GeoWeightPurity] (hg : X.Geometric) (hs : X.Semisimple) :
    ∃ W, Connects ι X W := by
  revert hg
  refine hs.induction (P := fun X => X.Geometric → ∃ W, Connects ι X W) ?_ ?_ ?_
  · intro X Y e ih hg
    obtain ⟨W, h⟩ := ih (e.geometric_iff.mpr hg)
    exact ⟨W, h.iso e⟩
  · intro hg
    have hw : (0 : FRep (QpBar p) (AbsGal F)).HasWeight ι 0 := FRep.hasWeight_zero ..
    obtain ⟨I, hI⟩ := (IsobarReciprocity.result hg hw).1.exists
    exact ⟨_, .single hg (by simp) hw hI⟩
  · intro X Y hs _ ih hg
    obtain ⟨hx, hy⟩ := FRep.geometric_prod_iff.mp hg
    obtain ⟨W, h⟩ := ih hy
    obtain ⟨w, hw⟩ := GeoWeightPurity.simple_weight hx hs ι
    obtain ⟨I, hI⟩ := (IsobarReciprocity.result hx hw).1.exists
    exact ⟨_, .add (.single hx hs.semisimple hw hI) h⟩

open BlochKato.GCC

variable (K e) [HasLoc K] [Weak K] [LiftAPI K] [FinMatch K]
  [LocCompatible K] [LocSM1 K] [ParamCorr K]

lemma Connects.tuned (h : Connects ι X W) : Tuned K e W := by
  induction h with
  | single hg _ hw hm =>
    apply tuned_single
    rw [coeff_response K e hg hw hm]
    exact Param.timeTrivial_comp_snd _
  | add _ _ ih ih' => exact ih.add ih'
  | iso _ _ ih => exact ih

lemma Connects.satake (h : Connects ι X W) : Satake ι X (read K e W) := by
  induction h with
  | @single X w I hg _ hw hm =>
    rw [read_single, coeff_response K e hg hw hm, response_eq_twist K ι e hg hw, Param.twist_twist,
      neg_div, add_neg_cancel, Param.twist_zero]
    exact _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.satake K e ι hg
  | add _ _ ih ih' =>
    rw [read_add]
    exact ih.prod ih'
  | iso _ e ih => exact ih.of_iso e.symm

variable [Corr K]

include K e in
lemma Connects.empty (h : Connects ι X W) (hz : X.dim = 0) : W = 0 := by
  apply read_inj (h.tuned K e)
  · intro w
    simp [Isobar.globalParam_zero]
  · simpa [read] using ((h.satake K e).dim.trans hz)

variable [SatakeAPI K]

include K e in
lemma Connects.unique (h : Connects ι X W) (h' : Connects ι X U) : W = U :=
  read_inj (h.tuned K e) (h'.tuned K e) ((h.satake K e).right_unique (h'.satake K e))

lemma criterion [GeoAPI] [GeoWeightPurity] (hg : X.Geometric) (hs : X.Semisimple) :
    Connects ι X W ↔ Tuned K e W ∧ Satake ι X (read K e W) := by
  refine ⟨fun h => ⟨h.tuned K e, h.satake K e⟩, fun ⟨ht, h⟩ => ?_⟩
  obtain ⟨U, hU⟩ := exists_strip ι hg hs
  have : W = U := read_inj ht (hU.tuned K e) (h.right_unique (hU.satake K e))
  exact this ▸ hU

end

section
/-! ## Operation rules -/

variable {E : Type} [Field E] [NumberField E] {k : ClosureHom ℚ E}

omit [HasCoeff K] in
private lemma pause_ind (a : MotionArc K k e) (P : Param (ZF K e)) :
    (P.ind a.map).comp (pause K k) = (P.comp (pause K e)).ind a.map := by
  apply Param.ind_restrict _ a.paramGoodInd a.paramGoodInd 1
  · intro x
    rw [mul_one, one_mul]
    rfl
  · rintro ⟨t, x⟩
    refine ⟨(t, x), (t⁻¹, 1), ?_⟩
    rw [mul_one, MotionArc.map_mk, map_one]
    exact Prod.ext (mul_inv_cancel t).symm (mul_one x).symm
  · rintro ⟨t, x⟩ ⟨u, y⟩ h
    rw [mul_one, one_mul] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact ⟨(t, y), Prod.ext rfl h₂.symm, Prod.ext h₁ rfl⟩

variable [PeriodRings] [LocalWDData] [GeoAPI] [GeoWeightPurity]
  [HasLoc K] [Weak K] [LiftAPI K] [FinMatch K] [IsobarReciprocity]
  [LocCompatible K] [LocSM1 K] [ParamCorr K] [Corr K] [SatakeAPI K]

private lemma outcome {P : Param (ZF K e)} {I : Isobar F}
    (hg : X.Geometric) (hs : X.Semisimple)
    (h : Satake ι X P) (hc : I.globalParam K e = P.comp (pause K e)) :
    Outcome K ι e X P I := by
  obtain ⟨W, hW⟩ := exists_strip ι hg hs
  have hr := (hW.satake K e).right_unique h
  refine ⟨W, hW, hr, ?_⟩
  apply Isobar.globalParam_injective K e
  rw [hc, ← hr, (hW.tuned K e).total]

variable (K e) (tr : Fun.TransferCoeff K)
include tr

private lemma res (a : MotionArc K e k) {W} (h : Connects ι X W) :
    Outcome K ι k (X.galRes a.f) ((read K e W).comp a.map) ((total W).bc a.f.base) := by
  apply outcome (h.geom.galRes a.f) _
    ((h.satake K e).res h.geom.finitelyRamified a)
  · rw [((tr.base a).bc _).eq, (h.tuned K e).total]
    ext
    rfl
  · exact (FRep.semisimple_comp_iff_of_finiteIndex ..).mpr h.ss

private lemma ind [IndGeomAPI] (a : MotionArc K k e) {W} (h : Connects ι X W) :
    Outcome K ι k (X.galInd a.f) ((read K e W).ind a.map) ((total W).ai a.f.base) := by
  apply outcome (h.geom.galInd a.f) (h.ss.ind _)
    ((h.satake K e).ind h.geom.finitelyRamified a)
  rw [((tr.base a).ai _).eq, (h.tuned K e).total, pause_ind]

private lemma tensor {W U} (h : Connects ι X W) (h' : Connects ι Y U) :
    Outcome K ι e (X.tensor Y) (read K e W * read K e U) ((total W).box (total U)) := by
  apply outcome (h.geom.tensor h'.geom) (h.ss.tensor h'.ss)
    ((h.satake K e).tensor (h'.satake K e))
  rw [(tr.box e _ _).eq, Param.comp_mul, (h.tuned K e).total, (h'.tuned K e).total]

private lemma schur_case {d : ℕ} (s : Equiv.Perm (Fin d) → ℤ) {W} (h : Connects ι X W) :
    Outcome K ι e (X.schur s) (schur s (read K e W)) (transferSchur s (total W)) := by
  apply outcome (geometric_schur s h.geom) (semisimple_schur s h.ss)
    (satake_schur s (h.satake K e))
  rw [coeff_transfer_schur tr.main, comp_schur, (h.tuned K e).total]

variable [Stabilizers K] [WeakCorr K]

omit tr in
private lemma dual {W} (h : Connects ι X W) :
    Outcome K ι e X.dual (read K e W).dual (total W).dual := by
  apply outcome h.geom.dual h.ss.dual (h.satake K e).dual
  rw [Isobar.globalParam_dual, (h.tuned K e).total, Param.dual_comp]

variable (ι) [HasPicard K] [TwistCorr K]

omit tr in
include K e in
private lemma one : Connects ι 1 (Finsupp.single 0 (Isobar.of (UCusp.trivial F))) := by
  have h : (Isobar.of (UCusp.trivial F)).globalParam K e = 1 := by
    rw [Isobar.globalParam, Isobar.coeff_of, coeff_trivial]
    simp
  apply (criterion K e (FRep.geometric_one ..) (by simp)).mpr
  constructor
  · apply tuned_single
    rw [h]
    simp
  · rw [read_single, h]
    simpa using Satake.one K e ι

theorem prove [IndGeomAPI] [IndFrobAPI] : Rules K ι e where
  assignment hg hs := by
    obtain ⟨W, h⟩ := exists_strip ι hg hs
    exact ⟨W, h, fun _ h' => Connects.unique K e h' h⟩
  spec h := by
    refine ⟨h.geom, h.ss, h.tuned K e, h.rank, h.empty K e, ?_⟩
    intro w hw
    obtain ⟨I, hI⟩ := (IsobarReciprocity.result h.geom hw).1.exists
    rw [h.unique K e (.single h.geom h.ss hw hI), total_single]
    exact ⟨rfl, hI⟩
  decodes := read_inj
  sum_dual_transfers I J := by
    constructor
    · apply Isobar.globalParam_injective K e
      rw [coeff_transfer_sum tr.main, Isobar.globalParam_add]
    · apply Isobar.globalParam_injective K e
      rw [coeff_transfer_dual tr.main, Isobar.globalParam_dual]
  one := one K ι e
  tensor := tensor K e tr
  dual := dual K e
  schur_rule s := schur_case K e tr s
  restrict a := res K e tr a
  induce a := ind K e tr a
  weight_tensor := FRep.HasWeight.tensor
  weights hg hw := ⟨hw.dual, fun s => weight_schur s hw,
    ⟨hw.galRes hg.finitelyRamified, hw.galInd hg.finitelyRamified⟩⟩

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Grades
