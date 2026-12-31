module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Refinement
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Density
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Approximating cuts: generic density, then regularization
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical
open scoped Ac

/-! ## Joint comparisons -/

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Family T}
  {J : Type} [Finite J] {y : J} {L : T.Level} {m : Mode} {f : Step D y m L .full}
  {X Y : (D.cat y L m).R.G}

theorem Joint.send_integral (j : Joint f) (A : (D.cat y L m).R.Bundle)
    (p : (j.a.bundle A).Cut) :
    j.send p =
      ((j.b.bundle (j.a.bundle A)).mapIso (f.bundle A) (j.i.c.app A.obj)).hom.push (j.b.g.sub p) := by
  rw [Joint.send, ← MapIso.fiber_bundle (m := j.a.toMap.seq j.b.toMap) (n := f.toMap) j.i.toIso A]
  congr 1
  rw [Bundle.map, Bundle.mapIso_hom, Bundle.map,
    show ((j.a.toMap.seq j.b.toMap).bundle A).iso = _ from j.a.seq_bundle_iso ..]

theorem Joint.nat (j : Joint f) (g : Mor X Y) :
    j.b.g.map (j.a.g.map g) ≫ₐ (j.i.g.app Y).hom = (j.i.g.app X).hom ≫ₐ f.g.map g :=
  j.i.g.natural g

theorem Sewn.push {p : Sb (f.g X)} (hp : Sewn f p) (g : Mor X Y) :
    Sewn f ((f.g.map g).push p) := by
  obtain ⟨j,p,rfl⟩ := hp
  exact ⟨j,(j.a.g.map g).push p, by
    rw [Joint.send, Joint.send, j.b.exactG.sub_push, ← Mor.seq_push, j.nat, Mor.seq_push]⟩

theorem Sewn.pull {p : Sb (f.g Y)} (hp : Sewn f p) (g : Mor X Y) :
    Sewn f ((f.g.map g).pull p) := by
  obtain ⟨j,p,rfl⟩ := hp
  refine ⟨j,(j.a.g.map g).pull p, (j.i.g.app X).hom_epic.pull_injective ?_⟩
  rw [Joint.send, Joint.send, (j.i.g.app X).hom_monic.pull_push, j.b.exactG.sub_pull,
    ← Mor.seq_pull, ← j.nat, Mor.seq_pull, (j.i.g.app Y).hom_monic.pull_push]

theorem Joint.send_wire (j : Joint f) (X : B.R.N) (p : Sb (j.a.g ((D.cat y L m).bundle X).gen)) :
    (f.giso X).hom.push (j.send p) = j.b.cut ((j.a.giso X).hom.push p) := by
  rw [Joint.send, BasedAddMap.cut, ← Mor.seq_push, j.i.gfits,
    show (j.a.seq j.b.toBasedMap).giso X = _ from j.a.seq_giso _ X,
    IsoA.trans_hom, AF.iso_hom, Mor.seq_push, j.b.exactG.sub_push]

theorem dist_hom {R : Arith} {X Y : R.G} (i : IsoA X Y) (p q : Sb X) :
    dist (i.hom.push p) (i.hom.push q) = dist p q := by
  refine le_antisymm (i.hom.dist_push_le _ _) ?_
  simpa only [i.hom_monic.pull_push] using i.hom.dist_pull_le (i.hom.push p) (i.hom.push q)

variable (d : D.Good) {q : LieQuotient T.K}
  (f : Step D y m (.lie q) .full)
include d

theorem dense_wire [T.ProductLaws] (X : B.R.N) :
    Dense {p : Sb (f.g ((D.cat y (.lie q) m).bundle X).gen) | Sewn f p} := by
  let S := D.cat y .full m
  intro p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨r,v,hv,hv'⟩ := T.approx_stages (S.see ((f.giso X).hom.push p)) ε hε
  obtain ⟨j,hj⟩ := joint_exists f d (q ⊔ r) (Level.lie_le_lie.mpr le_sup_left)
  obtain ⟨u,rfl⟩ := ((d.scene y (.lie j.q) m).good.shows v).mpr (T.mem_stages.mpr fun i =>
    T.stage_mono i (Level.lie_le_lie.mpr (hj.symm ▸ le_sup_right)) (T.mem_stages.mp hv i))
  refine ⟨j.send ((j.a.giso X).hom.pull u), ⟨j,_,rfl⟩, ?_⟩
  rw [← dist_hom (f.giso X), j.send_wire X, (j.a.giso X).hom_epic.push_pull,
    ← show dist (S.see _) (S.see _) = _ from S.emb.dist_app ..,
    j.b.tracks.cut _, Move.emb_id]
  exact hv'

theorem dense [T.ProductLaws] (X : (D.cat y (.lie q) m).R.G) :
    Dense {p : Sb (f.g X) | Sewn f p} := by
  obtain ⟨W,Z,i,k,hi,hk⟩ := (d.scene ..).good.generates.generic X
  intro p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v,hv,hv'⟩ := Metric.mem_closure_iff.mp
    (dense_wire d f W ((f.g.map i).push ((f.g.map k).pull p))) ε hε
  have hc := lt_of_le_of_lt ((f.g.map k).dist_push_le _ _)
    (lt_of_le_of_lt ((f.g.map i).dist_pull_le _ _) hv')
  rw [(f.exactG.map_monic hi).pull_push, (f.exactG.map_epic hk).push_pull] at hc
  exact ⟨_, (Sewn.pull hv i).push k, hc⟩

/-! ## Recover degree using regularization -/

omit d

/-- Dense cuts `P` approximate jointly in distance and degree if the `reg`
supremum based at a P-cut may be taken among P-cuts (`vote`). -/
theorem recover {R : Arith} [Coherent R] (A : R.Bundle) {P : Set A.Cut} (h : Dense P)
    (vote : ∀ q ∈ P, ∀ a t, 0 < t → a < A.degree.reg t q →
      ∃ u ∈ P, ((a + t * dist u q : ℝ) : EReal) < A.d u)
    (p : A.Cut) {x z : EReal} (hx : x < A.d p) (hz : A.d p < z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ P, dist p u < ε ∧ A.d u ∈ Set.Ioo x z := by
  obtain ⟨δ, hδ, up⟩ := Metric.eventually_nhds_iff.mp (Coherent.usc A p _ hz)
  let r := min ε δ / 2
  have hr : 0 < r := half_pos (lt_min hε hδ)
  obtain ⟨c,hc⟩ := Coherent.bounded A
  obtain ⟨a,hxa,hap⟩ := EReal.exists_between_coe_real hx
  obtain ⟨t,ht⟩ := exists_gt (max 0 ((c-a) / r))
  obtain ⟨ht, ht'⟩ := max_lt_iff.mp ht
  obtain ⟨q,hpq,hreg⟩ := (mem_closure_iff_nhds'.mp (h p)) _
    (Filter.inter_mem (Metric.ball_mem_nhds p hr)
      ((A.degree.lipschitz_reg ht.le).continuous.continuousAt (lt_mem_nhds
        (EReal.coe_lt_coe_iff.mp (hap.trans_le (A.degree.le_reg ht.le p))))))
  obtain ⟨u,hu,hu'⟩ := vote q q.property a t ht hreg
  have small : dist u q.val < r := (mul_lt_mul_iff_right₀ ht).mp (by
    linarith [EReal.coe_lt_coe_iff.mp (hu'.trans_le (hc u)), (div_lt_iff₀ hr).mp ht'])
  have hd : dist u p < min ε δ := (dist_triangle u q.val p).trans_lt
    ((add_lt_add small hpq).trans_eq (add_halves _))
  exact ⟨u,hu,dist_comm p u ▸ (lt_min_iff.mp hd).1, hxa.trans
    ((EReal.coe_le_coe <| le_add_of_nonneg_right <| mul_nonneg ht.le dist_nonneg).trans_lt hu'),
    up (lt_min_iff.mp hd).2⟩

variable {f : Step D y m L .full}

include d in
theorem Joint.d_send (j : Joint f) (A : (D.cat y L m).R.Bundle) (p : (j.a.bundle A).Cut) :
    (f.bundle A).d (j.send p) = (j.a.bundle A).d p := by
  have := (d.scene y .full m).good.coherent
  have := (d.scene y (.lie j.q) m).good.coherent
  rw [j.send_integral A, Bundle.d_iso]
  exact j.b.strong.d _ _

include d

public theorem refinement [T.ProductLaws] : Refinement D where
  motion _ _ _ u _ hg := scale_motion_d d u hg
  approx {J} _ y m q f A p hp ε hε := by
    have := (d.scene y .full m).good.coherent
    have hx : (f.bundle A).d p - ε < (f.bundle A).d p := by
      rw [hp.d_eq, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      exact sub_lt_self _ hε
    have hz : (f.bundle A).d p < (f.bundle A).d p + ε := by
      rw [hp.d_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right _ hε
    refine (recover (f.bundle A) (dense d f A.gen) ?_ p hx hz hε).elim (by
      rintro _ ⟨⟨j,u,rfl⟩,hd,hu⟩
      rw [Joint.d_send d j A] at hu
      exact ⟨j,u,Bundle.d_ne_bot.mp ((bot_le.trans_lt hu.1).ne'),hd,(Joint.d_send d j A _).symm,hu⟩)
    rintro _ ⟨j,v,rfl⟩ a t ht ha
    have := (d.scene y (.lie j.q) m).good.coherent
    rw [j.send_integral A, Bundle.reg_iso _ _ _ _ ht.le,
      j.b.strong.reg _ _ ht.le, ← not_le, Degree.reg_le_iff _ ht.le] at ha
    push Not at ha
    obtain ⟨u,hu⟩ := ha
    refine ⟨j.send u, ⟨j,u,rfl⟩, ?_⟩
    rw [Joint.d_send d j A, Joint.send, Joint.send, dist_hom, j.b.dist_g_sub]
    exact hu

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
