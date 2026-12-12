module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorF
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.HodgeAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.A.PeriodSubspace
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Mu
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameAdapted

/-! # Cocharacter and filtration algorithm -/

public section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep MumfordTate Groups
open scoped PeriodScope

/-! ## Filtration test for anchors -/

lemma semi_frame [EDR] [EDRHodge] [ESATheory] : Can (
    ECELL ℚ X, INPUT (i p : ℤ), EIX n, INPUT f : X.Frames (algebraMap ℚ ℂ) i n,
      INPUT v, semi (v ∈ f.FD p)) := by
  eff_intro' X i p n f v
  eff_change semi (f.d.equivFun.symm v ∈ X.FD i p)
  rw [Module.Basis.equivFun_symm_apply]
  eff

theorem SemiF.assemblyStep [ArchTateTheory] [EDR] [EDRHodge] [ESATheory] : SemiF where
  can := by
    eff_intro pp K a i v
    rw [show (a.sys pp K).FdR RI.hod i = (a.frame.anchor pp).FdR RI.hod i from rfl,
        Cell.Frames.anchor, RSys.sum_FdR, mem_sumSub,
        Cell.Frames.sys_FdR, tate_FdR]
    eff_apply can_semi_and
    · eff_apply semi_vecSpan _ _ (v ∘ .inl)
      · eff
      · eff_apply semi_frame <;> eff
      · eff
    eff_intro _
    eff_cases h : i ≤ 1
    · eff
    · simp only [ite_eq_left h, Submodule.mem_top]
      eff
    rw [ite_eq_right h, Submodule.mem_bot]
    eff_apply can_semi_of_decide
    eff_apply esa.decide
    eff_change esa (fun _ : Unit => (fun j => algebraMap qbar ℂ (v (.inr j))) = 0)
    esa_eff

open scoped KZScope

lemma linSpace_of_esa [Toolkit] : Can (
    ENF K, EIX n, ALL (s : Submodule ℂ (n → ℂ)) (_ : DefinedOver K (SetLike.coe s)),
      esa (· ∈ s) ⟶ₑ linSpace K s) := by
  eff_intro' K n s hd
  eff_obtain A hA : FIND A : Σ d, Matrix n (Fin d) K,
      (A.2.map (algebraMap K ℂ)).mulVecLin.range = s
  · eff_search
    · obtain ⟨_,hr,_,he⟩ := hd.exists_minj_range (Fintype.card_fin _).symm
      obtain ⟨A,rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
      exact ⟨⟨_,A⟩,he⟩
    · eff
    eff_intro A
    eff_apply can_semi_of_decide
    simp only [SetLike.ext_iff, LinearMap.mem_range, mulVecLin_apply]
    eff_apply esa.decide
    esa_eff
  rw [← hA]
  eff_apply can_linSpace_range <;> eff

/-! ## Certificate search -/

private lemma anchor (pp : PP) (K : IntermediateField ℚ ℂ) (a : ProperAnchor) :
    MuCert.Anchor (a.sys pp K) (.inr ()) := by
  rw [ProperAnchor.sys, Cell.Frames.anchor, RSys.base_sum]
  exact MuCert.anchor_sum _ Cell.Frames.dualTate_pos

private abbrev Params (m : Type) [DecidableEq m] [Fintype m] :=
  ((m → ℤ) × GL m qbar) × GL m qbar

local notation "ι" => GeneralLinearGroup.map (algebraMap qbar ℂ)

variable [Toolkit] (pp : PP) [Rich pp] [SemiF]

private lemma can_cert : Can (
    EGEO pp K n X, INPUT a : ProperAnchor,
    FIND d : Params n × Params a.idx,
      MuCert.Cert X (a.sys pp K) (.inr ())
        d.1.1.1 d.2.1.1 (ι d.1.1.2) (ι d.2.1.2) (ι d.1.2) (ι d.2.2)) := by
  eff_intro' K n X hX a
  eff_search
  · have hx := (compared hX).mhs
    have hy := (compared (Rich.proper (pp := pp) a K)).mhs
    obtain ⟨w,z,b,c,p,q,h⟩ := MuCert.exists_cert (anchor pp K a) hx.exhausts hy.exhausts
      (fun i => (hy.defined_FdR i).weaken (nf_le_qbar K))
    exact ⟨(((w,b),p),((z,c),q)),h⟩
  · eff
  eff_intro d
  eff_have := can_esa_period _ qbar (X.sum (a.sys pp K)).P
  · eff
  · eff
  · eff
  eff_have := can_esa_mt K _ _ (compared_sum hX a)
  · eff
  · eff
  · eff
  simp only [MuCert.Cert, ← and_assoc]
  eff_apply can_semi_and
  · eff_apply can_semi_of_decide
    eff_apply esa.decide
    unfold Round.tau
    esa_eff
  eff_intro _
  eff_apply can_semi_forall_finite
  · eff
  eff_intro i
  rw [← map_mul]
  eff_apply SemiF.can pp K a _ ((d.2.2 * d.2.1.2).val.col i)
  all_goals eff

variable [RatGenMHS] [RegularMu]

private lemma can_answer : Can (
    EGEO pp K n X, FIND b : Params n,
      MuCert.Answer X b.1.1 (ι b.1.2) (ι b.2)) := by
  eff_intro' K n X hX
  eff_obtain e he := (can_extractor pp) K n X hX
  · eff
  · eff
  · eff
  eff_obtain d hd := (can_cert pp) K n X hX e.anchor
  · eff
  · eff
  · eff
  · eff
  eff_use d.1
  · eff
  exact hd.sound (anchor pp K _) he (compared hX).mhs.exhausts
    (compared (Rich.proper (pp := pp) _ _)).mhs
    (compared_sum hX _).period

theorem adapted : J.AdaptedAlgorithm (Geometric pp) := by
  apply sysReduction
  eff_intro' K n X hX
  eff_obtain b hb := (can_answer pp) K n X hX
  · eff
  · eff
  · eff
  eff_use b
  · eff
  exact ⟨hb.mu, hb.torsor, fun i v => by
    rw [hb.fil, weightedBasisFil_mem_iff, map_inv, map_mul]⟩

/-- All geometric answers. -/
theorem answers [Eliminate] : SysReduction (sysPeriodData (Geometric pp)) geoAnswers := by
  apply sysReduction
  eff_intro' K n X hX
  eff_split
  · eff_apply can_torsorAnswers K n X (compared hX) <;> eff
  eff_split
  · eff_apply can_subspaceAnswers K n X (compared hX) <;> eff
  eff_obtain b hb := (can_answer pp) K n X hX
  · eff
  · eff
  · eff
  eff_split
  · eff_use b.1
    · eff
    exact hb.mu
  eff_intro i
  eff_apply linSpace_of_esa K n _ ((compared hX).mhs.defined_FdR i)
  · eff
  · eff
  simp only [hb.fil, weightedBasisFil_mem_iff]
  esa_eff

end OAI.NumberTheory.Transcendence.Effective.Anchor
