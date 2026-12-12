module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XMatchCore
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XWeight
public import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI
import OAI.NumberTheory.Transcendence.MixedTate.AV.ROne

/-!
# Matching realizations

We prove the explicit realization agrees with cell realization in
compatible frames (constructed by matching the two bases).
Consistency of periods is by calculation of the relevant integrals;
agreement of filtrations is by one inclusion and automatic strictness.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Groups AGp Geo Cell Module Matrix

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.derivedF DiffSpace.sectionsF DiffSpace.incF DiffSpace.leF
  DiffSpace.intoF DiffSpace.incΓF DiffSpace.leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Deligne.extend Geo.dRforms SFT.extractD Cell.extractD


local notation "σ" => algebraMap qbar ℂ

section
variable [ExpTheory] [GeometryTheory] {n : Type} [DecidableEq n] [Fintype n]

namespace OneMotive.Frame

variable {M : OneMotive qbar} (f : M.Frame n) (r : M.cell.Frames (algebraMap qbar ℂ) 1 n)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma coord_of_b (hb : r.b = (M.bettiRule qbarPt).basis (Basis.ofEquivFun f.B)) :
    (M.bettiRule qbarPt).Coord f.vec r where
  eq x i := by rw [hb, ← BettiRule.Q_inc, BettiRule.Q_basis_apply]; rfl

variable [Mixed] [Resolution]

omit [DecidableEq n] in
lemma W_le_dotPerp (hc : (M.bettiRule qbarPt).Coord f.vec r) (w : ℤ) :
    f.W w ≤ dotPerp (r.W (-1-w)) := by
  unfold W
  split
  · rw [Frames.W, W_bot_of_neg _ _ _ _ (by omega), Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr r.bijective_B.injective, dotPerp_bot]
  split
  · subst w
    rw [Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    exact mem_dotPerp.mpr fun y hy => (hc.dot x y).trans (M.Z_W_zero σ hy x hx)
  split
  · subst w
    rw [Submodule.span_le]
    rintro _ ⟨x,⟨hx,hp⟩,rfl⟩
    exact mem_dotPerp.mpr fun y hy => (hc.dot x y).trans (M.Z_W_one σ hy x hx hp)
  · exact bot_le

variable [MumfordTate.FrameMixed] [Extraction] [RealizationTheory]

lemma matches_of_b_d
    (hb : r.b = (M.bettiRule qbarPt).basis (Basis.ofEquivFun f.B))
    (hd : ∀ i, r.d i = f.E.deRham (f.D.dualBasis i)) :
    f.Matches r := by
  have hc := f.coord_of_b r hb
  have := M.semi.qp
  have := M.semi.good.connected qbarPt
  refine ⟨?_, f.E.pullD_bijective σ, fun i => by rw [hd, f.E.pullD_deRham σ], ?_⟩
  · intro i a b γ
    rw [← Labels.hRel_lam]
    exact Rat.cast_injective (hc.eq (M.labels.lam M.u qbarPt γ) i)
  obtain ⟨X,hx⟩ := f.exists_model.exists
  refine (r.eq_dual_of_le hx.isMHS ?_ ?_ ?_) ▸ hx
  · exact hc.P_eq f.D _ _ hx.lift (fun i x => by rw [hd, f.E.Z_period_deRham])
  · rw [hx.W]
    exact f.W_le_dotPerp r hc
  · rw [hx.F]
    apply hc.le_dotPerp_F _ _ f.period_vec
    · intro c h
      exact M.labels.Z_factor_F σ M.u M.semi.good h
    · rintro (a|a)
      · exact zero_le_one
      · exact le_rfl

variable [UVETheory]

lemma matches_right : ∃ r, f.Matches r :=
  ⟨⟨(M.bettiRule qbarPt).basis (Basis.ofEquivFun f.B),
    f.D.dualBasis.map (LinearEquiv.ofBijective _ (f.univ.deRham_bijective σ))⟩,
    f.matches_of_b_d _ rfl (fun _ => by simp)⟩

lemma matches_left : ∃ f : M.Frame n, f.Matches r := by
  obtain ⟨b,hb⟩ := (M.bettiRule qbarPt).basis_surjective r.b
  obtain ⟨E,he⟩ := M.exists_universal qbarPt
  obtain ⟨D,hD⟩ := exists_deRham_basis (he.deRham_bijective σ) r.d
  exact ⟨⟨E,he,b.equivFun,D⟩, matches_of_b_d _ r (by simpa using hb.symm) hD⟩

end OneMotive.Frame

namespace AGp.Frame

variable [Mixed] [MumfordTate.FrameMixed] [Extraction] [RealizationTheory]
  {A : AGp (Sp qbar)} (f : A.Frame n) (r : (single A.alg).Frames (algebraMap qbar ℂ) 1 n)

lemma matches_of_b_d [PreconnectedSpace (A.pt qbarPt)]
    (hb : r.b = f.mark.betti) (hd : ∀ i, r.d i = f.E.deRham (f.D.dualBasis i)) :
    f.Matches r := by
  have ha := f.av.toGood
  refine ⟨?_, f.E.pullD_bijective σ ha, fun i => by rw [hd, f.E.pullD_deRham σ ha], ?_⟩
  · intro i x γ
    rw [hb, ← hBettiQ_loopLog, Mark.betti_eval, Mark.basisRat_repr]
  let v (x : A.lattice qbarPt) (i) := (f.mark.rat.symm (A.incQ qbarPt x) i : ℂ)
  have hv (x) : f.mark.period (v x) = x.val := by
    unfold v
    rw [Mark.period_rat, LinearEquiv.apply_symm_apply]
    rfl
  have hc : (A.bettiRule qbarPt).Coord v r :=
    ⟨fun x i => by rw [hb, Mark.betti, ← BettiRule.Q_inc, BettiRule.Q_basis_apply]; rfl⟩
  obtain ⟨X,hx⟩ := f.exists_model.exists
  refine (r.eq_dual_of_le hx.isMHS ?_ ?_ ?_) ▸ hx
  · refine hc.P_eq f.D (Subtype.val ∘ f.E.liftZ qbarPt) _ ?_
      (fun i x => by rw [hd, f.E.Z_period_deRham _ ha]; rfl)
    intro x
    have eq : f.E.p.dQ qbarPt ⟨f.dr (X.P.val *ᵥ v x), hx.mem _⟩ = A.incQ qbarPt x :=
      Subtype.ext ((hx.proj _).trans (hv x))
    apply_fun f.E.liftQ qbarPt at eq
    rw [VecExt.liftQ_dQ, VecExt.liftQ_incQ] at eq
    exact congrArg Subtype.val eq
  · have := f.av.projective
    have := ha.smooth
    intro w
    rw [hx.W, W]
    split
    · rw [Frames.W, projective_W_bot _ _ _ (by omega), Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr r.bijective_B.injective, dotPerp_bot]
    · exact bot_le
  · have := f.av.qp
    rw [hx.F]
    exact hc.le_dotPerp_F Subtype.val _ hv (fun _ => Z_factor_F σ ha) (fun _ => le_rfl)

variable [UVETheory]

lemma matches_right : ∃ r, f.Matches r := by
  have := f.av.toGood.connected qbarPt
  exact ⟨⟨f.mark.betti,
    f.D.dualBasis.map (LinearEquiv.ofBijective _ (f.univ.deRham_bijective σ f.av.semi))⟩,
    f.matches_of_b_d _ rfl (fun _ => by simp)⟩

lemma matches_mark [PreconnectedSpace (A.pt qbarPt)] (ha : A.AbVar)
    (m : A.Mark qbarPt n) (hm : r.b = m.betti) :
    ∃ f : A.Frame n, f.mark = m ∧ f.Matches r := by
  obtain ⟨E,he⟩ := ha.exists_universal qbarPt
  obtain ⟨D,hD⟩ := exists_deRham_basis (he.deRham_bijective σ ha.semi) r.d
  exact ⟨⟨ha,E,he,m,D⟩, rfl, matches_of_b_d _ r hm hD⟩

lemma matches_left (ha : A.AbVar) : ∃ f : A.Frame n, f.Matches r := by
  have := ha.toGood.connected qbarPt
  obtain ⟨b,hb⟩ := (A.bettiRule qbarPt).basis_surjective r.b
  obtain ⟨f,_,hf⟩ := matches_mark r ha (ha.markQ b) (by rw [Mark.betti, ha.markQ_basisRat, hb])
  exact ⟨f,hf⟩

end AGp.Frame

end

theorem FrameMatching.assemblyStep [GeometryTheory] [Mixed] [Resolution]
    [MumfordTate.FrameMixed] [Extraction] [RealizationTheory] [UVETheory] :
    FrameMatching where
  one _ := ⟨fun f => f.matches_right, fun r => OneMotive.Frame.matches_left r⟩
  av ha := ⟨fun f => f.matches_right, fun _ => AGp.Frame.matches_left _ ha⟩

theorem MotiveMatch.assemblyStep [ExpTheory] [GeometryTheory] [Mixed] [Resolution]
    [MumfordTate.FrameMixed] [Extraction] [RealizationTheory] [UVETheory] :
    MotiveMatch where
  one _ _ := by
    constructor
    · rintro ⟨f,hf⟩
      obtain ⟨r,hr⟩ := f.matches_right
      exact ⟨r,hf.unique hr.model⟩
    · rintro ⟨r,rfl⟩
      obtain ⟨f,hf⟩ := OneMotive.Frame.matches_left r
      exact ⟨f,hf.model⟩
  av ha _ := by
    constructor
    · rintro ⟨f,hf⟩
      obtain ⟨r,hr⟩ := f.matches_right
      exact ⟨r,hf.unique hr.model⟩
    · rintro ⟨r,rfl⟩
      obtain ⟨f,hf⟩ := AGp.Frame.matches_left r ha
      exact ⟨f,hf.model⟩
  mark ha m r hm := by
    obtain ⟨f,e,hf⟩ := AGp.Frame.matches_mark r ha m hm
    exact ⟨f,e,hf.model⟩

end OAI.NumberTheory.Transcendence
