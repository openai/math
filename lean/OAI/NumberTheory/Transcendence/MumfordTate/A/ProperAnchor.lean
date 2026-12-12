module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorAlgo
public import OAI.NumberTheory.Transcendence.MumfordTate.A.KZScope
public import OAI.NumberTheory.Transcendence.MumfordTate.A.FrameEnum
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomAPI

/-! # Enumerating anchors -/

@[expose] public noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Deep Groups MumfordTate

/-- Searchable anchors: smooth projective terms and integral Betti frame. -/
structure ProperAnchor where
  cell : SCell ℚ
  i : ℤ
  d : ℕ
  frame : cell.obj.Frames (algebraMap ℚ ℂ) i (Fin d)
  terms (j) : Smooth (cell.obj.X j).π ∧ IsProjective (cell.obj.X j).π
  integral : cell.obj.IntegralBasis _ _ frame.b

instance : ERep ProperAnchor :=
  ⟨fun a => getE a.cell ∧ₑ getE a.i ∧ₑ getE a.d ∧ₑ getE a.frame⟩

namespace ProperAnchor

@[effect]
lemma projections : Can (INPUT a : ProperAnchor,
    getE a.cell ∧ₑ getE a.i ∧ₑ getE a.d ∧ₑ getE a.frame) := by
  eff_intro (a,h)
  eff_apply h

@[effect]
lemma eff_mk : Can (INPUT (A : SCell ℚ) (i : ℤ) (d : ℕ)
      (f : A.obj.Frames (algebraMap ℚ ℂ) i (Fin d)),
    ALL ht hi, getE (mk A i d f ht hi)) := by
  eff_intro A i d f _ _
  eff_change getE A ∧ₑ getE i ∧ₑ getE d ∧ₑ getE f
  eff

class Searchable : Prop where
  can : Can (enumerate ProperAnchor)

attribute [effect] Searchable.can

theorem Searchable.assemblyStep [CellAPI] [FrameEnum] [GeomAPI] [SchAPI]
    [IntegralEff] [ESATheory] : Searchable where
  can := by
    eff_enum fun p : (Σ A : SCell ℚ, Σ i : ℤ, Σ d : ℕ,
        {f : A.obj.Frames (algebraMap ℚ ℂ) i (Fin d) //
          (∀ j, Smooth (A.obj.X j).π ∧ IsProjective (A.obj.X j).π) ∧
          A.obj.IntegralBasis _ _ f.b}) =>
      ProperAnchor.mk p.1 p.2.1 p.2.2.1 p.2.2.2.val p.2.2.2.property.1 p.2.2.2.property.2
    · exact fun a => ⟨⟨_,_,_,a.frame,a.terms,a.integral⟩,rfl⟩
    · eff
    · eff

abbrev idx (a : ProperAnchor) := Fin a.d ⊕ Unit

abbrev sys (a : ProperAnchor) (pp : PP) (K : IntermediateField ℚ ℂ) : Sys K a.idx :=
  (a.frame.anchor pp).base bot_le

abbrev et (a : ProperAnchor) (K : IntermediateField ℚ ℂ) : GK K →* GL a.idx ZHat :=
  a.cell.obj.etPlus K a.frame.b

@[effect]
lemma idx_eff : Can (INPUT a : ProperAnchor, finData a.idx) := by
  unfold idx
  eff

lemma realizes [Cell.EtActionFacts] (a : ProperAnchor) (pp : PP)
    (K : IntermediateField ℚ ℂ) (p σ) :
    (a.sys pp K).rho p σ = realize (a.et K) p σ :=
  a.frame.anchor_realizes pp a.integral K p σ

end ProperAnchor

open scoped KZScope

class FrameKZ : Prop where
  cell : Can (EFIELD K, ALL s : K →+* ℂ, (INPUT x, exactC (s x)) ⟶ₑ
    ECELL K X, INPUT i, ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n],
      finData n ⟶ₑ INPUT f : X.Frames s i n, getE f.period)
  tate : Eff tateSys.P

attribute [effect] FrameKZ.cell FrameKZ.tate

theorem FrameKZ.assemblyStep [Cell.HBFinite] [Cell.Frames.PeriodBC] [EDRPeriod]
    [TateKZ] [KZPI] : FrameKZ where
  cell := by
    eff_intro' K s X i n f
    eff_have : getE f.period⁻¹
    · eff_apply can_GL_of_val
      · eff
      eff_intro a j
      eff_apply KZPI.of_kz
      eff_apply Anchor.kz_cell
      all_goals eff
    rw [← inv_inv f.period]
    eff
  tate := by
    eff_apply can_GL_of_val
    · eff
    eff_intro i j
    eff_apply KZPI.of_kz
    eff_change kz tatePeriod
    eff_apply TateKZ.can

@[effect]
lemma ProperAnchor.period [FrameKZ] [ESATheory] [KZPI] :
    Can (ALL (pp : PP) (K : IntermediateField ℚ ℂ),
      INPUT a : ProperAnchor, getE (a.sys pp K).P) := by
  eff_intro pp K a
  eff_change getE (a.frame.anchor pp).P
  rw [a.frame.anchor_P]
  eff_apply can_GL_of_val
  · eff
  rw [glSum_val]
  eff

end OAI.NumberTheory.Transcendence.Effective
