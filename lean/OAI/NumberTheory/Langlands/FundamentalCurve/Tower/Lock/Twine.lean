module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockSecant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockCollapse
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.WireSys.UL.FlagPass

/-! Secant invariance test. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

open Filter WireSys
open scoped _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] (L : T.Lock)
variable [RankQuotients.{0}] [T.SecantLaws]
variable {I J : Type} [Finite J] {U : UFrame I} {z : I → J → T.Z} {X : B.R.N}

lemma twine (he : T.Escapes z U.f) (g : I → (L.prod J).Spec L.unary)
    (hg : ∀ i, L.Places (fun j => L.shift (z i j)) (g i))
    (a : T.Z) (comm : ∀ i j, Commute a (z i j))
    (x : (L.prod J).Flag X) :
    Tendsto (fun i => dist ((L.shift a).flag ((g i).flag x)) ((g i).flag x)) U.f
      (𝓝 (dist ((L.act fun _ => a).flag x) x)) := by
  obtain ⟨_,⟨Q⟩⟩ := (bdd_const U L.unary).exists_ul
  let := Q.complete_of_inputs
  obtain ⟨e,hd,_⟩ := L.secant he Q
  have e₁ : Q.liftSpec g = e.spec := by
    refine L.spec_ext _ _ fun j _ y => ?_
    rw [UL.liftSpec_sp, hd]
    exact congrArg Q.cls (funext fun i => hg i j y)
  let g' := fun i => (L.shift a).spec.comp (g i)
  have e₂ : Q.liftSpec g' = (e.comp (L.act fun _ => a)).spec := by
    refine L.spec_ext _ _ fun j _ y => ?_
    rw [UL.liftSpec_sp, Emb.comp_app, L.act_axis, hd]
    refine congrArg Q.cls (funext fun i => ?_)
    dsimp only [g']
    rw [Spec.comp_sp, hg i, Emb.spec_sp, ← Emb.comp_app, ← Emb.comp_app]
    unfold shift
    rw [← RightAct.act_mul, ← RightAct.act_mul, (comm i j).eq]
  have h := Q.tendsto_flag_dist
    (Q.rep_spec (e.comp (L.act fun _ => a)) g' (by intro y; rw [← Emb.spec_sp, ← e₂]; rfl) x)
    (Q.rep_spec e g (by intro y; rw [← Emb.spec_sp, ← e₁]; rfl) x)
  rw [Emb.comp_flag, e.isometry_flag.dist_eq] at h
  simpa only [g', Spec.comp_flag, Emb.spec_flag] using h

/-- Invariance passes from recoveries along a commuting secant. -/
lemma fixed_of_recover [L.CanFold] (he : T.Escapes z U.f)
    (a : T.Z) (comm : ∀ i j, Commute a (z i j)) (x : (L.prod J).Flag X)
    (y : I → L.unary.Flag X) (hy : ∀ i, (L.shift a).flag (y i) = y i)
    (recovers : ∀ ε > 0, ∀ᶠ i in U.f, ∃ g,
      L.Places (fun j => L.shift (z i j)) g ∧ dist (g.flag x) (y i) ≤ ε) :
    (L.act fun _ => a).flag x = x := by
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  let P i g := L.Places (fun j => L.shift (z i j)) g
  have ex (i) : ∃ g, P i g ∧
      ((∃ g, P i g ∧ dist (g.flag x) (y i) ≤ ε/2) → dist (g.flag x) (y i) ≤ ε/2) := by
    by_cases h : ∃ g, P i g ∧ dist (g.flag x) (y i) ≤ ε/2
    · exact ⟨_, h.choose_spec.1, fun _ => h.choose_spec.2⟩
    obtain ⟨g,hg⟩ := L.exists_places (z i)
    exact ⟨g,hg,fun e => (h e).elim⟩
  choose g hg gg using ex
  refine le_of_tendsto (L.twine he g hg a comm x) ?_
  filter_upwards [recovers _ (half_pos hε)] with i hi
  refine (dist_triangle _ ((L.shift a).flag (y i)) _).trans ?_
  rw [(L.shift a).isometry_flag.dist_eq, hy, dist_comm (y i)]
  linarith [gg i hi]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
