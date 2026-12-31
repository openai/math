module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Entry
public import OAI.NumberTheory.Langlands.AG.ValEnv.Extend

/-!
# Extending a touch to a Bar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space IsLocalRing

variable {R : Roster}

private lemma bar (v : ValEnv R.k) [IsAlgClosed v.K]
    {S : Shape R} {O : Layer S} {T : Trait S} {M : Model O T}
    (x : M.space v.R) (h : M.param.val x ≠ 0)
    (norm : v.val (v.ι (M.param.val x)) = 1) :
    ∃ (b : Bar R) (y : M.space b.v.R),
      M.flexBase.app y = b.t ∧ ∃ hy,
      VDivR.eval b.v y hy = VDivR.eval v x h := by
  let t := M.flexBase.app x
  have full : VClosed v.R := VClosed.of_frac v.K
  let F := ResidueField v.R
  let red : v.R ⟶ CommAlgCat.of R.k F :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom _ _ _)
  let : IsAlgClosed F := full.field_quotient (residue _) residue_surjective
  have : CharP v.R R.p := charP_of_injective_algebraMap (algebraMap R.k _).injective _
  have : CharP F R.p := charP_of_injective_algebraMap (algebraMap R.k _).injective _
  have := full.perfect R.p
  have := (VClosed.field F).perfect R.p
  refine ⟨{ v, t, full, nz := h, K := F, red, loc := ?_, zero := ?_ },x,rfl,h,rfl⟩
  · constructor
    intro x h
    exact (isUnit_map_iff (residue v.R) x).mp h
  · apply (ConcreteCategory.bijective_of_isIso (core.proj R.p (CommAlgCat.of R.k F))).injective
    rw [map_zero]
    unfold t
    rw [← M.flexBase.naturality]
    change M.param.val _ = _
    rw [← M.param.map]
    change residue v.R (M.param.val x) = 0
    rw [residue_eq_zero_iff]
    intro hu
    exact zero_ne_one ((v.val_isUnit hu).symm.trans norm)

theorem quenched (R : Roster)
    (reg : ∀ {X : Space R.k} {G : GD X} {t : Parameter G} (d : VDivR t),
      (VHeight.ofDivR t d).Regular) :
    Quenched R where
  enlarge := by
    intro _ _ _ M a
    obtain ⟨v,⟨e⟩,alg⟩ := ValEnv.extend_algClosed a.A
    have nz : M.param.val (M.space.map e.r a.x) ≠ 0 := by
      rw [← M.param.map]
      exact e.ne_r a.hx
    obtain ⟨b,x,t,h,g⟩ := bar v _ nz (by rw [← M.param.map, e.val_r a.hx]; exact a.norm)
    refine ⟨b,x,t,h,g.trans ?_⟩
    exact LinearMap.ext fun d => ((reg d).ext e a.x a.hx nz).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
