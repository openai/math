module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat

/-! # Prolonging an affine functor to form completion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

section

variable {C : Ac.{0}} {R S : Arith} {F : AF C R.B} {G : AF C S.B}
    (m : BasedAddMap F G)

theorem affineCut {a b} (h : m.Affine a b) : CutAffine F G m.cutHom a b := by
  intro X p hp
  have k := Bundle.d_ne_bot.mp hp
  rw [m.cutHom_app,(m.isSat_sub k.isSat).d_eq,BasedAddMap.sub,
    S.deg_push_of_monic (m.ciso X).hom_monic,k.d_eq,EReal.toReal_coe]
  rw [AF.sub,S.deg_range_of_monic (m.exactC.map_monic (Sb.incl_monic _)), h,
    ← Bundle.rank_fiber, k.fiber_sat]

end

open WireSys
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G]
  {s : Sample P G} {M : Model s.D}
  {N : Model s.D} {c d : Bool}

theorem exists_over [BasedLiftAPI c]
    (h : Valid s.D c M) (k : Valid s.D d N) (cd : c ≤ d) :
    ∃ e, Over M N e := by
  have le : c = true → d = true := fun e => le_antisymm (by cases d <;> decide) (e ▸ cd)
  exact h.full.exists_lift_map h.generates N (fun u => k.complete (le u)) (.id _)
    (fun _ y _ => (k.degree y).trans (h.degree y).symm)

theorem wider [BasedLiftAPI d] [BasedTestAPI] {F : AF R.N N.R.B}
    (h : Valid s.D c M) (k : Valid s.D d N) (m : BasedAddMap M.F.toAF F)
    {a b r} (ha : m.Affine a b) (hr : m.ScalesRank r) :
    ∃ n : BasedAddMap N.F.toAF F,
      n.Affine a b ∧ n.ScalesRank r ∧
      ∀ ⦃X : R.N⦄ (y : s.D.sub.sys.pred X), n.cut (N.cut y) = m.cut (M.cut y) := by
  let i := k.full.inducedEmb M (.id _)
  let f := m.cutHom.comp i.toHom
  have fy {X : R.N} (y : s.D.sub.sys.pred X) : f (N.cut y) = m.cut (M.cut y) := by
    change m.cut (i (N.cut y)) = _
    rw [k.full.inducedEmb_cut]
    rfl

  have rk {X : R.N} (y : s.D.sub.sys.pred X) :
      N.R.rank (N.cut y).obj = M.R.rank (M.cut y).obj :=
    (N.emb.rk_app _).trans (M.emb.rk_app _).symm
  have aff : CutAffine N.F.toAF F f a b := by
    intro X p
    obtain ⟨y,rfl⟩ := k.full p
    have e : (N.F.bundle X).d (N.cut y) = (M.F.bundle X).d (M.cut y) :=
      (k.degree y).trans (h.degree y).symm
    rw [fy, e, rk]
    exact affineCut m ha _
  obtain ⟨n,hn,na⟩ := BasedLiftAPI.additive _ _ _ k.generates k.complete aff
  refine ⟨n,na, ?_,fun _ y => (hn _).trans (fy y)⟩
  apply BasedTestAPI.scales_rank n k.generates.generic
  intro X p
  obtain ⟨y,rfl⟩ := k.full p
  rw [hn,fy,rk,m.rank_cut,hr]

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
