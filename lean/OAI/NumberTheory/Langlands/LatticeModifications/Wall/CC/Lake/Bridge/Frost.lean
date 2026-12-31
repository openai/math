module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Bridge.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lock
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlat

/-!
# Stationarity and booklet on a bridge
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} {e : Season f F} {X : D.PeakBody f}
open Deck
namespace Lake.Bridge
variable (b : Bridge X) {A : R.Alg}

open Sampling Duo Filter
open scoped OnPeak

variable [PlateauAPI R] [LyricFlat R] (h : e.Active D.T D.N)

include b h

lemma solid : ∃ s : ℝ, 0 < s ∧ ∀ m d, Stable s ((b.play h).recite m d) := by
  obtain ⟨s,hs,k⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (PlateauAPI.park b.valid X.r (F:=F) (b.play h).pos)).exists
  refine ⟨s,hs,fun m d a w x v hv =>
    (LyricFlat.smooth b.valid (b.play h) m d a w).2 (fun z z' => ?_)⟩
  have u p := k _ _ ((hv p).1.aligned hs) d v _ ((hv p).2) _ _
    ((b.play h).arrived d x v) ((b.play h).arrived d (a.eval p) _)
  exact (u z).symm.trans (u z')

lemma readflat [VistaAPI S] (d j m) : ReadsFlat (X.dome.fare e d j m) := by
  intro _ _ _ _ _ _ _ a w
  obtain ⟨g,c,k⟩ := (LyricFlat.smooth b.valid (b.play h) (b.flame j m) d a w).1
  refine ⟨-g,c.neg,fun z => ?_⟩
  have eq := b.flame_fare h (fanout e (a.eval z) (w.atPt z)) d j m
  rw [fanout_vec] at eq
  rw [Pi.neg_apply,k]
  exact neg_eq_iff_eq_neg.mpr eq

lemma stationary (hc : BoxReady e.C) : X.dome.Stationary e where
  plateau := by
    obtain ⟨s,hs,k⟩ := b.solid h
    obtain ⟨t,r⟩ := lock h hc hs
    refine ⟨t,fun {x} hx y hy => ?_⟩
    obtain ⟨p,l,a,a',rfl,rfl,g⟩ := r x hx y hy
    refine ⟨p,l,fun d => LinearMap.ext fun m => ?_⟩
    rw [← b.torch_survey h,← b.torch_survey h]
    exact (g _ (k (b.torch m) d)).symm
  stone d z := by
    obtain ⟨z,rfl⟩ := exists_x z
    filter_upwards [(X.r.lc z.pilot.badge.inspector (X.r.pick _ d)).mem_nhds rfl]
      with d' hd x hx hs
    obtain ⟨s,hs,hs'⟩ := hs
    obtain ⟨u,p,q⟩ := exists_ply hc (.const hs) z hs'
    obtain ⟨_,a,r,-,rfl⟩ := stage_has h hc _ hx q
    have badge : z.pilot.badge = a.x.pilot.badge := by
      rw [← r]
      exact ((slide_near (Tune.ofFramed z) (.const hs) p).aligned hs).badge
    have l := b.perch.flew h d a.x a.vec
    rw [b.perch.survey h d a l]
    apply b.perch.survey h d' a
    refine ⟨⟨l.layer.param,l.layer.data,?_⟩,l.dir⟩
    rw [l.layer.pick,← badge]
    exact congrArg _ hd.symm
  covariant d x hx g := by
    obtain ⟨a,rfl⟩ := exists_cradle h hc hx
    refine LinearMap.ext fun m => ?_
    rw [← a.smul_site h,← b.torch_survey h,← b.torch_survey h]
    exact (b.play h).recite_natural _ d a.x a.vec g
  scalar d x hx := by
    obtain ⟨a,rfl⟩ := exists_cradle h hc hx
    obtain ⟨t,k⟩ := b.perch.touch h d a
    erw [k,LinearMap.smul_apply,t.eval_scalar,smul_eq_mul,mul_one]
  nonneg d x hx m hm := by
    obtain ⟨a,rfl⟩ := exists_cradle h hc hx
    obtain ⟨t,k⟩ := b.perch.touch h d a
    erw [k]
    exact mul_nonneg h.L_pos.le (t.eval_nonneg hm)

end Lake.Bridge
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
