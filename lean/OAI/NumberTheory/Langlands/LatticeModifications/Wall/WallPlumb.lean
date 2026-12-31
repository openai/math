module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plumbing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hose
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aligned
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc.Faucet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
import OAI.AlgebraicGeometry.Langlands.Ban.BanTest
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Layer points and their interpolation -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands
open AG Space _root_.CategoryTheory

lemma Ground.line_affine (G : Ground) : IsAffine G.line :=
  (G.meadow_affine Unit).of_iso
    { hom := ⟨fun v => v (),fun _ _ => rfl⟩
      inv := ⟨fun a _ => a,fun _ _ => rfl⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

lemma Shape.finite_atlas_affine {R : Roster} (S : Shape R) (l : ℕ) : IsAffine (S.atlas l) := by
  rcases eq_or_ne l 0 with rfl|h
  · rw [Nat.cast_zero]
    have := S.atlas_zero_iso
    exact IsAffine.pt.of_iso (asIso (toPt (S.atlas 0))).symm
  · have : NeZero l := ⟨h⟩
    exact reed_open.1

lemma Ground.proj_bij (G : Ground) (A : G.Alg) [PerfectRing A G.p] :
    Function.Bijective (core.proj G.p A) :=
  (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

lemma FieldOver.local_red {G : Ground} (F : FieldOver G) : IsLocalHom F.red.hom := by
  constructor
  intro x h
  have hne : F.residue x ≠ 0 := (show IsUnit (F.residue x) from h).ne_zero
  exact unitBall.isUnit_iff.mpr (le_antisymm x.property (not_lt.mp (mt F.residue_eq_zero.mpr hne)))

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R} {F : FieldOver R.toGround}

namespace Reading

variable (r : Reading D O) {t : unitBall F.K}

/-- The chosen residual lift agrees with the residual image. -/
lemma lies_over (ht : 0 < -Real.log ‖t‖) (u : R.line F.ring) (hu : core.proj R.p _ u = t)
    (p : Pilot S F) (d : D.Stone) :
    (R.line ×ₛ S.atlas O.level).map F.red (u,(S.forget le_top).app p.data) =
      O.forget.app (O.spIncl.app (r.pick p.badge.inspector d)) := by
  refine Prod.ext ?_ ?_
  · change R.line.map _ _ = O.t.app _
    refine Eq.trans ?_ (r.pick p.badge.inspector d).property.symm
    apply (R.proj_bij _).1
    rw [map_zero]
    refine (ConcreteCategory.congr_hom (core.map_proj R.p F.red) u).trans ?_
    change F.red (core.proj _ _ u) = 0
    rw [hu]
    exact F.residue_eq_zero.mpr (lt_of_not_ge fun h =>
      (neg_pos.mp ht).not_ge (Real.log_nonneg h))
  · change (S.atlas O.level).map F.red _ = O.spBase.app _
    rw [← (S.forget le_top).naturality,p.red,r.base]
    rfl


lemma finds [ChartedAPI R.k] (ho : O.Valid) (ht : 0 < -Real.log ‖t‖)
    (p : Pilot S F) (d : D.Stone) :
    ∃! x, r.Arrived t p d x := by
  obtain ⟨u,hu⟩ := (R.proj_bij F.ring).2 t
  obtain ⟨x,hx,ex⟩ := ho.hose_fill F.ball_vClosed F.red F.local_red _ _ (r.lies_over ht u hu p d)
  refine ⟨x, ⟨(congrArg _ (congrArg Prod.fst hx)).trans hu, congrArg Prod.snd hx, ex⟩,
    fun y hy => ho.hose F.ball_vClosed F.red F.local_red ?_ (hy.pick.trans ex.symm)⟩
  rw [hx]
  exact Prod.ext ((R.proj_bij _).1 (hy.param.trans hu.symm)) hy.data

end Reading


section flat

variable {C : Scene S F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

private lemma test_red (b : (F.perf A).poolBall) :
    (∀ e : A →ₐ[F.K] F.K, ((F.eval e).poolBallMap ≫ F.red) b = 0) ↔
      (F.perf A).pnBall b < 1 := by
  constructor
  · intro h
    exact Ban.lt_one_of_test b.val (fun e => F.residue_eq_zero.mp (h e))
  · intro h e
    exact F.residue_eq_zero.mpr ((F.eval e).bound b.val |>.trans_lt h)

private lemma bare_exists (O : Layer S) (u : R.line F.ring) (a : C.FlatArc A) :
    ∃ x : (R.line ×ₛ S.atlas O.level) (F.perf A).poolBall,
      x.1 = R.line.map (F.perf A).incl.poolBallMap u ∧
      ∀ e : A →ₐ[F.K] F.K,
        (R.line ×ₛ S.atlas O.level).map (F.eval e).poolBallMap x =
          (u,(S.forget le_top).app (a.eval e).pilot.data) := by
  obtain ⟨z,hz⟩ := S.full_bijective (A := (F.perf A).poolBall) |>.2 a.tune.data
  refine ⟨(_,(S.forget le_top).app z),rfl,fun e => Prod.ext ?_ ?_⟩
  · have eq : (F.perf A).incl.poolBallMap ≫ (F.eval e).poolBallMap = 𝟙 F.ring :=
      congrArg Osc.Hom.poolBallMap (F.eval e).comp_incl
    exact (R.line.map_comp _ _ u).symm.trans (by rw [eq,Space.map_id])
  · refine ((S.forget le_top).naturality ..).symm.trans (congrArg _ ?_)
    apply S.full_bijective.1
    rw [S.full_map,hz,Scene.Framed.pilot_full]
    rfl

open Scene in
lemma Scene.FlatArc.stable_badge (a : C.FlatArc A) (x y : A →ₐ[F.K] F.K) :
    (a.eval x).pilot.badge = (a.eval y).pilot.badge := by
  obtain ⟨s, hs, z, h⟩ := a.flat
  have k (x) : Tune.Near (.const s) (a.evalTune x) (Tune.ofFramed z) := by
    have := h.map (F.eval x)
    rwa [Tune.map_const, Tune.const_osc] at this
  exact (((k x).trans (k y).symm).aligned hs).badge

end flat

theorem plumb (R : Roster) [ChartedAPI R.k] : Plumbing R where
  unique ho _ _ r _ ht := r.finds ho ht
  flat := by
    intro S O ho F D r t ht C A _ _ _ _ _ _ a d
    obtain ⟨u,hu⟩ := (R.proj_bij F.ring).2 t
    obtain ⟨e₀⟩ := Affinoid.nonempty_pt (A := A) F.K
    obtain ⟨x,hx,ex⟩ := bare_exists O u a
    obtain ⟨B,g,hg,z,hz⟩ := hose_chart ho.charted (A := R.home) (VClosed.field R.k)
      (O.spIncl.app (r.pick (a.eval e₀).pilot.badge.inspector d))
    have ez (e) : g.app z = O.spIncl.app (r.pick (a.eval e).pilot.badge.inspector d) := by
      rw [hz,a.stable_badge e₀ e]
    let Y := R.line ×ₛ S.atlas O.level
    have hy : IsAffine Y := IsAffine.of_pullback (prod.isPullback ..) R.line_affine
      (S.finite_atlas_affine _) .pt

    obtain ⟨v,hv,ev⟩ := Osc.faucet hy (ho.etale hg).smooth x z _ test_red (fun e => by
      unfold Y; erw [Space.map_comp,ex,comp_app,ez e]
      exact r.lies_over ht u hu _ _)
    refine ⟨B,g,hg,v,z,?_,?_⟩
    · have eq : O.t.app (g.app v) = _ := (congrArg Prod.fst hv).trans hx
      rw [eq,← hu]
      exact ConcreteCategory.congr_hom (core.map_proj _ _) _
    · intro e
      have ex' := ex e
      erw [← hv,← (g ≫ O.forget).naturality,comp_app] at ex'
      refine ⟨⟨(congrArg _ (congrArg Prod.fst ex')).trans hu, congrArg Prod.snd ex', ?_⟩,ev e⟩
      erw [← g.naturality,Spec_map,Category.assoc,ev,ez e]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
