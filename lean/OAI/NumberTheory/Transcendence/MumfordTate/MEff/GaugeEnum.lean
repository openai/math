module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.GaugeSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme
public import OAI.NumberTheory.Transcendence.Eff.Vector

/-! # Enumeration of simple displays of gauge vertices -/

public section
open AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.Effective.DGaugeVertex

local macro "VIEW " K:ident ppSpace s:ident ", " t:term : term =>
  `(ALL ($K:ident : Type) [Field $K] [ERep $K] ($s:ident : $K →+* ℂ), $t)

lemma can_data :
    Can (VIEW K s, INPUT v : DGaugeVertex s,
      cellData v.X ∧ₑ getE v.i ∧ₑ finData v.n ∧ₑ getE v.b) := by
  eff_intro' K s (v,h)
  eff_apply h

section
attribute [local irreducible] cellData
attribute [effect] can_data
end

@[effect] lemma can_pack :
    Can (VIEW K s, ECELL K X, INPUT i : ℤ,
      ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n],
      finData n ⟶ₑ INPUT b : Basis n ℚ (X.HB (Sp.pt s) ℚ i),
      getE (pack X i b)) := by
  eff_intro' K s X i n b
  eff_change cellData X ∧ₑ getE i ∧ₑ finData n ∧ₑ getE b
  eff

lemma can_enum_simple [CellAPI] [BettiCompute] [AnSA] [FullMapAPI] :
    Can (EFIELD K, ALL s : K →+* ℂ, baseExact (Sp.pt s) ⟶ₑ
      enumerate {v : DGaugeVertex s // v.Simple}) := by
  eff_intro' K s
  classical
  eff_enum fun p : Σ (X : SCell K) (i : ℤ) (n : SIndex),
      Basis n ℚ (X.obj.HB (Sp.pt s) ℚ i) =>
    ⟨pack p.1.obj p.2.1 p.2.2.2, p.1.simple, p.2.2.1.simple⟩
  · rintro ⟨v,hv⟩
    refine ⟨⟨⟨displayCell v.X, hv.1⟩, v.i, ⟨v.n, hv.2⟩, v.b⟩, ?_⟩
    apply Subtype.ext
    change @pack K _ s v.X _ v.i v.n (Classical.typeDecidableEq v.n) _ _ v.b = v
    rw [Subsingleton.elim (Classical.typeDecidableEq v.n) v.dec]
    rfl
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective.DGaugeVertex
