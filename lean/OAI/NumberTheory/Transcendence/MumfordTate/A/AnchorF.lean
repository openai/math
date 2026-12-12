module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSupply
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum

/-! # Filtration on the anchor -/

public section

open Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep Groups MumfordTate

lemma tate_F [ArchTateTheory] (p : ℤ) :
    tateSys.dual.F RI.hod p = if p ≤ 1 then ⊤ else ⊥ := by
  change (archTate ⊥).dual.F id p = _
  rw [← gm_frames_arch _ (algebraMap ℚ ℂ), Cell.Frames.arch_F,
      ← Cell.Frames.mhs_F, gm_frames_mhs]
  rfl

lemma tate_FdR [ArchTateTheory] (p : ℤ) :
    tateSys.dual.FdR RI.hod p = if p ≤ 1 then ⊤ else ⊥ := by
  rw [RSys.FdR, tate_F, RSys.dRSub_eq_glSub]
  split <;> simp

theorem bounds [ArchTateTheory] (pp : PP) (h : (Geo.LogOpen ℚ).Qiso) :
    Can (ANCHOR X i n f, FIND W, Round.HodgeBounds (f.anchor pp) W) := by
  eff_intro' X i n f _
  let W := Finset.univ.sup (fun j => (i - X.deg j).toNat) + 1
  have hp : 0 < W := Nat.succ_pos _
  eff_use W
  · unfold W; eff
  constructor
  · rw [Cell.Frames.anchor, RSys.sum_F, tate_F, ite_eq_left (by omega), Cell.Frames.sys_F,
      Cell.Frames.F, Cell.F, Cell.FD_eq_top_of_qiso _ _ h (by omega),
      (X.isBC_period _ _).spanMap_top, Submodule.comap_top,
      sumSub_inf, Submodule.comap_top, Submodule.comap_top, inf_top_eq]
  · rw [Cell.Frames.anchor, RSys.sum_F, tate_F, ite_eq_right (by omega), Cell.Frames.sys_F,
      Cell.Frames.F, Cell.F_eq_bot_of_lt, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr f.bijective_B.injective, sumSub_sup]
    · simp
    · intro j
      have : (i - X.deg j).toNat < W :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (i - X.deg j).toNat) (Finset.mem_univ j))
      omega

open scoped PeriodScope

lemma semi_vecSpan [ESATheory] : Can (
    EIX n, ALL s : Submodule ℚ (n → ℚ), (INPUT v, semi (v ∈ s)) ⟶ₑ
      INPUT v, semi (vecMap (algebraMap qbar ℂ) v ∈ vecSpan (algebraMap ℚ ℂ) s)) := by
  eff_intro' n s v
  rw [IsScalarTower.algebraMap_eq ℚ qbar ℂ, ← vecSpan_vecSpan,
    vecMap_mem_vecSpan_iff, vecSpan_eq_span, ← Set.range_domRestrict,
    ← Finsupp.range_linearCombination, LinearMap.mem_range]
  eff_change semi (∃ y, Finsupp.linearCombination qbar
      (fun w : {x // x ∈ s} => (algebraMap ℚ qbar) ∘ w.val) y = v)
  eff

class SemiF : Prop where
  can : Can (ALL (pp : PP) (K : IntermediateField ℚ ℂ),
    INPUT (a : ProperAnchor), INPUT i v,
      semi (vecMap (algebraMap qbar ℂ) v ∈ (a.sys pp K).FdR RI.hod i))

/-! ## Semialgebraic cocharacters -/

@[effect] lemma esa_weightDiag [ESABase] :
    Can (ECODE X, EIX n, INPUT w : n → ℤ, SAINPUT t : X → ℂˣ,
      esa (fun x => weightDiag w (t x))) := by
  eff_intro' X n w t
  eff_change esa (fun x => ((weightDiag w (t x)).val, (weightDiag w (t x))⁻¹.val))
  simp only [← map_inv, weightDiag_val]
  esa_eff

@[effect] lemma esa_weightedBasisHom [ESABase] :
    Can (ECODE X, EIX n, INPUT w : n → ℤ, SAINPUT b : X → GL n ℂ, SAINPUT t : X → ℂˣ,
      esa (fun x => weightedBasisHom w (b x) (t x))) := by
  eff_intro' X n w b t
  simp only [weightedBasisHom_apply]
  esa_eff

end OAI.NumberTheory.Transcendence.Effective.Anchor
