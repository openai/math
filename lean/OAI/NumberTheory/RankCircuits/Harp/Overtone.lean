/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Semitone

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

variable {I A B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {u : Query z.E I} {X : z.Z.Pt}
  {a : QPack z.E I A} {c : A ⟶ᵢ ℝˢ}
  {d : QPack z.E I B} {e : B ⟶ᵢ ℝˢ}

open Classical

theorem chirp_component [HFinite I] (v : P.Valid g u) {r}
    (e : EmitAt z.E u.rate 0 (hval r)) :
    z.chirp (P.rod u.vec) u.test u.rate r = z.plunk P (u.component r) := by
  rw [chirp, ite_eq_left e, z.plunk_literal _ (v.component r).literal]
  simp only [Query.component,line,Query.doubleStop_vec,Query.doubleStop_rate,
    Query.doubleStop_test,rod_timesRow,ratio,ite_eq_left e,up]

theorem plunk_apply (P : Pool z.E I) (u X) :
    z.plunk P u X = Scale.sum (fun r => z.chirp (P.rod u.vec) u.test u.rate r X) :=
  Loss.rsum_apply (by legal) X

variable {z}

omit [z.Ukulele] in
private theorem weighted_one {q} (f : Fine z.E g q) (x : topS.R) :
    Scale.sum (fun r => tuning (if EmitAt z.E q 0 (hval r) then rho z.E q r ^ 2 else 0)) * x = x := by
  let c (r) := if EmitAt z.E q 0 (hval r) then rho z.E q r ^ 2 else 0
  have m r : g.Mod (c r) := by unfold c; split <;> trop [f.rho_mod r]
  change Scale.sum (fun r => tuning (c r)) * x = x
  simp only [fun r => tuning_eq ((m r).mono (by trop))]
  rw [Scale.sum_res (by unfold c; legal) (fun r => (m r).mono (by trop)),
    show hsum c = 1 from sum_rho_sq _ f.1, Scale.res_one, one_mul]

/-- Portrait preserves cost through g: apply literal-rate case to
ladder components; portrait transports shapes linearly
(through g) so can use quadratic law to price components. -/
theorem ConcertLaw.portrait (law : z.ConcertLaw g P.expanded X)
    (h : P.Ready g) (v : P.Valid g u) :
    z.plunk P u X =ₐ[g.v] z.plunk P.expanded (P.portrait u) X := by
  have := h.small.finite
  have := rung_small z.E h.scope
  rw [z.plunk_apply, ← weighted_one v.fine (z.plunk P.expanded _ X)]
  vfocus_sum
  intro r
  split
  · rw [z.chirp_component v ‹_›]
    exact (law.clear h (v.component r)).trans
      (law.singleton (h.portrait_clear (v.component r).toValid)
        (h.portrait_clear v) (v.fine.rho_mod r) (h.component_portrait v r))
  · rw [chirp,ite_eq_right ‹_›,tuning_zero,zero_mul,Loss.zero_apply]
    rtrop

theorem ConcertLaw.gallery (law : z.ConcertLaw g P.expanded X)
    [topS.Small A] (h : P.Ready g) (v : P.Combo g a c) :
    z.yieldSum P X a c =ₐ[g.v] z.yieldSum P.expanded X (P.gallery a) c := by
  have := v.small
  unfold yieldSum
  vfocus_sum
  intro i
  rw [gallery_apply]
  xrtrop only [law.portrait h (v.valid i),v.mod i,h.scope]

theorem Resonates.expands (r : z.Resonates g P X) :
    z.Sounding g P.expanded X :=
  ⟨r.ready.expands,r.gentle,r.fits,fun c => by
    have := r.ready.small.finite
    rw [← z.plunk_collapse]
    exact r.plays (r.ready.collapse_clear c).toValid⟩

/-- Gram law including virtual queries (nonnegative portfolios). -/
theorem Resonates.compare [z.PitchEngine] (r : z.Resonates g P X)
    [topS.Small A] [topS.Small B] [HFinite A] [HFinite B]
    (ca : P.Combo g a c) (cd : P.Combo g d e)
    (same : ∀ b i j, P.gram a c b i j =ₐ[g.v] P.gram d e b i j) :
    z.yieldSum P X a c =ₐ[g.v] z.yieldSum P X d e := by
  have law : z.ConcertLaw g P.expanded X := r.expands.law
  refine (law.gallery r.ready ca).trans (AlmostEq.trans ?_ (law.gallery r.ready cd).symm)
  apply law (r.ready.gallery_bright ca) (r.ready.gallery_bright cd)
  intro b i j
  exact (r.ready.gram_gallery ca b i j).trans (((same b _ _).mul_left
    ((r.ready.projection_mod i).mul (r.ready.projection_mod j))).trans
      (r.ready.gram_gallery cd b i j).symm)

end OAI.NumberTheory.RankCircuits.Archive
