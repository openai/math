module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.Dynamic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Projection
public import OAI.NumberTheory.Langlands.WireSys.Emb.RootGen.FixedDescent

/-!
# Root extensions do not add constants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

open CategoryTheory.Langlands

variable (e : T.Active y) (A : T.Atlas) [A.Valid] {w : ℝ}

variable {e} {S : WireSys B.R.N} {E : e.Extension S} [T.ProductLaws]
  {a : S.RightAct T.Z}

private abbrev del (y : J) : {j // j ≠ y} ↪ J :=
  ⟨Subtype.val,Subtype.val_injective⟩

private theorem del_const :
    (T.reindex (del y)).range = T.const y := by
  ext X x
  refine (ProductLaws.reindex_iff (del y) x).trans ?_
  refine ⟨fun h => h y ?_, ?_⟩
  · rintro ⟨⟨j,hj⟩,e⟩
    exact hj e
  · intro h j hj
    have : j = y := of_not_not fun n => hj ⟨⟨j,n⟩,rfl⟩
    exact this.symm ▸ h

variable [e.Here] [e.Valid] [e.tower.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [S.Independent] [S.Attained] [B.Valid] [Transverse.BaseStrongAPI] [Transverse.BaseTailsAPI] [WitnessAPI]

theorem Extension.Dynamic.captures_of_gen (ha : E.Dynamic a) (eff : EffectiveTheorem.{0})
    (gen : E.extend.RootGen) (ih : (T.prod {j // j ≠ y}).AllSplit) : E.CapturesClear := by
  constructor
  intro X x hx
  have := targets_transverse E.extend
  refine gen.descend_constants (targets_tails E.extend) eff ha.stable ha.compact_fix
    (E.extend.comp (T.reindex (del y))) ?_ ih (ha.clear_fix x hx)

  rw [Emb.range_comp, del_const]
  ext Y y'
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,rfl⟩,(ha.extend_fix p).mpr hp⟩
  · rintro ⟨⟨p,rfl⟩,hp⟩
    exact ⟨p,(ha.extend_fix p).mp hp,rfl⟩

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
