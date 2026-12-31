module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Route
public import OAI.NumberTheory.Langlands.OrbitsRestrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoDepth
import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.InclIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Colength

/-!
# Routing motions at wider levels
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable [HaveSpectrum] {L M : T.Level}
variable {m : BasedMap (L.horiz false).F (M.horiz false).F}
variable (h : L ≤ M) (d : L.D.sub.IsInclusion M.D.sub m)

public lemma exists_wider (h : L ≤ M) :
    ∃ m : BasedMap (L.horiz false).F (M.horiz false).F,
      L.D.sub.IsInclusion M.D.sub m :=
  (HaveRestricts.restricts (quotientPoints h).le).exists_inclusion

include d in
lemma restrict_see (x : M.Pt) (X : L.H.C) :
    x (m.c X) = restrictPt h x X := by
  change _ = L.D.sub.restrictSpec M.D.sub x.toPoint X
  rw [(HaveRestricts.restricts d.le).eq_restrict d]
  rfl

omit [HaveSpectrum] [B.Valid] [T.Valid] in
private lemma depth_rewrite {X Y : L.H.Bundle} (f : Mor X.gen Y.gen)
    (n : AddMap M.H B.R) {p : B.R.Place} (e : p.Eval) :
    e.depth (n.bundle (m.bundle X)) (n.bundle (m.bundle Y)) (n.g.map (m.g.map f)) =
      e.depth ((m.toAddMap.seq n).bundle X) ((m.toAddMap.seq n).bundle Y)
        ((m.toAddMap.seq n).g.map f) :=
  (congrArg₂ (fun i j => e.depth
    {n.bundle (m.bundle X) with iso := i} {n.bundle (m.bundle Y) with iso := j}
    (n.g.map (m.g.map f))) (m.toAddMap.seq_bundle_iso n X) (m.toAddMap.seq_bundle_iso n Y)).symm

variable [BasedUniqueAPI] [ResolutionAPI false] [T.FeeLift]
variable [B.R.Spot] [M.CompactLaws] [L.WindowDepth] [M.WindowDepth]
include d

public theorem routing_rise : L.Routing M m.toAddMap (restrictCompactPt h) 1 := by
  obtain ⟨i⟩ := d.realize_iso (L.D.sub.horiz_valid false (by simp))
    (M.D.sub.horiz_valid false (by simp))
  refine ⟨one_pos,fun X => m.rank_eq X.gen,?_,?_,?_⟩
  · obtain ⟨ℓ,w⟩ := FeeLift.lift (T := T)
    intro X ht
    have : IsTorsion (m.c X) := ⟨(m.g.map_isZero ht.zero).of_iso (m.fiber.app X)⟩
    rw [← w M, one_mul, ← w L]
    let n := (L.horiz false).realize
    have : IsTorsion (n.c X) := ⟨(n.g.map_isZero ht.zero).of_iso (n.fiber.app X)⟩
    symm
    exact ℓ.iso (X := n.c X) (i.c.app X).symm
  · intro x hx
    exact Or.inr ⟨_, fun k => hx ((isCompact_orbit_restrictPt_iff h x).mp k),
      restrict_see h d x⟩
  · intro x X Y g _
    have e : L.tangent x.eval = (restrictCompactPt h x).point := by
      rw [point_restrictCompactPt, ← restrict_tangent h, x.tangent_eval]
    rw [EReal.coe_one,one_mul,WindowDepth.depth_of x _ _ x.tangent_eval,
      WindowDepth.depth_of _ _ _ e, depth_rewrite]
    exact x.eval.depth_iso_g i.toIso _ _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
