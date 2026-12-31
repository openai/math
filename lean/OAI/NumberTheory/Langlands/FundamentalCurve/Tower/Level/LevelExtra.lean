module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompleteWord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.AmpPack
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Additional bridges for the level API -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac
open Shadow

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] (L : T.Level)

instance [L.Supply] : L.wires.AmpPack where
  amp_pack V h := by
    obtain ⟨U,hu,hU⟩ := L.pack V (Cardinal.mk_nat.le.trans Cardinal.aleph0_lt_continuum.le) h
    exact ⟨U,hu.symm ▸ one_pos,hU⟩

theorem wires_size (X : B.R.NG) : L.wires.size X = len _ (B.R.nGen X) :=
  (len _).rk_aid (B.R.nGen X)

theorem wires_rank_nWeak {X Y : B.R.N} (i : Mor X Y) :
    L.wires.score.rank (B.R.nWeak.map i) = (len _).rk i := by
  change (len _).rk (B.R.nGen.map i) = _
  rw [← i.factor_incl, AF.map_seq, (len _).rk_epic_seq (B.R.exact_nGen.map_epic i.factor_epic),
    (len _).rk_monic (B.R.exact_nGen.map_monic i.range.incl_monic), i.factor_incl]
  rfl

variable [L.CoreScores]

theorem clear_nWeak {X Y : B.R.N} (i : Mor X Y) :
    L.wires.score.Clear (B.R.nWeak.map i) :=
  (L.clear_iff_integral _).mpr ⟨B.R.nObj.map i,rfl⟩

theorem clear_iff_nWeak {X Y : B.R.N} (f : Mor (B.R.nWeak X) (B.R.nWeak Y)) :
    L.wires.score.Clear f ↔ ∃ i : Mor X Y, B.R.nWeak.map i = f :=
  L.clear_iff_integral _

theorem clearFactors : L.wires.ClearFactors := by
  intro X Y f hf
  obtain ⟨i,rfl⟩ := (L.clear_iff_nWeak (X := X) (Y := Y) f).mp hf
  exact ⟨_,_,_, L.clear_nWeak i.factor, L.clear_nWeak i.range.incl,
    (L.wires_size _).trans (L.wires_rank_nWeak i).symm,
    (B.R.nWeak.map_seq ..).symm.trans (congrArg _ i.factor_incl)⟩

theorem sliceBound : B.model.SliceBound L.score :=
  L.frame_good.sliceBound L.clearFactors
