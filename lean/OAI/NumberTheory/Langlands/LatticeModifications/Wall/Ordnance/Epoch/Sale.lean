module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.OpenWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Reserve

/-!
# Refinement and approximation at the level of sales

Sell in an open region directly. This avoids any need to relate
downstairs prices to upstairs prices on **new** rigs introduced
internally in an openness witness.

Based also on earlier `../../../PressureRoots/Opener` (especially transport of costs) and
`../../../CrownSeat` (transport of measurements).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch

open Campaign Sampling AG PressureRoots Filter _root_.Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Ordnance S}
  {X Y : A.Rig} {C : Scene S F} {t : unitBall F.K} (u : A.Epoch)

set_option backward.isDefEq.respectTransparency.types false in
private lemma tab_pull (a : X.Arrow Y) (b J) :
    tab (u.ledger.crop Y) (a.transplant.fee b) (EPicR.pull a.transplant.map J) =
      tab (u.ledger.crop X) b J := by
  have eq := u.paid.load a.move J (fun f => if 0 < f b then 1 else 0)
  simp only [mul_pos_iff_of_pos_left (u.armed.policy.positive _),
    ite_mul, one_mul, zero_mul] at eq
  exact congrArg ((S.dim.factorial : ℝ) * ·) eq

variable (h : A.Active C t)
include u h

private lemma post_pull (a : X.Arrow Y) (d) :
    Y.M.post Y.r t C (a.transplant.fee d) = X.M.post X.r t C d := by
  funext s x
  change Y.M.read Y.r t x s (a.transplant.fee d) = X.M.read X.r t x s d
  obtain ⟨f, rfl⟩ := Scene.strings_surjective x
  have c := u.cal h Y
  obtain ⟨y, hy⟩ := (c.unique f.pilot s).exists
  have hx := hy.mono a.map a.reads
  rw [a.unit, PNat.one_coe, pow_one] at hx
  rw [c.read_spec f hy, (u.cal h X).read_spec f hx]
  exact congrArg ((-Real.log ‖t‖) • ·)
    (VDivR.eval_pull _ (hy.touch c.pos).hx a.farmMap.gdMap a.farmMap.away d)

variable {l : Lens C}

private lemma accepts_pull (a : X.Arrow Y) {L} (ok : X.M.accepts X.r t C L l) :
    Y.M.accepts Y.r t C (EPicR.pull a.transplant.map L) l := by
  obtain ⟨p, d, rfl, eq⟩ := ok
  refine ⟨p, a.transplant.fee d, ?_, ?_⟩
  · rw [map_add, u.armed.pull_hrz, (u.body.rig_transfer a).cl]
  · rw [u.post_pull h a]
    exact eq

public lemma sale {wt}
    (g : ∀ X : A.Rig, Keeper h (u.cal h X) (u.ledger.crop X) wt)
    {b J} (o : OpenWall X b J) {m ω} (hm : 0 < m)
    (money : tab (u.ledger.crop X) b J < ω)
    {d e} (trigger : b = d - e)
    {L : EPicR X.farm.special.gd} (ok : X.M.accepts X.r t C L l)
    (pad : J - (L - X.farm.cl d) ∈ X.farm.special.gd.weak) :
    ∃ T : Booth A.D.plaques C.Strings, T.ball = C.ball ∧
      T.OpenForSale (VG F.K) wt S.dim ω ∧
      l.Flashes T (fun s x => X.M.post X.r t C d s x - m) (X.M.post X.r t C e) 1 := by
  induction o with
  | @seen X b J test =>
    subst b
    rw [← add_sub_cancel (tab (u.ledger.crop X) (d - e) J) ω]
    simp only [tab, map_sub, sub_pos] at money ⊢
    refine (g X).sel_sale ok d e J (fun i hi => ⟨test _ ?_, Farm.mild_of_weak pad _⟩)
      hm (sub_pos.mpr money)
    rwa [map_sub, sub_pos]
  | pull a _ ih =>
    rw [← u.post_pull h a d, ← u.post_pull h a e]
    rw [← u.tab_pull a] at money
    refine ih money ?_ (u.accepts_pull h a ok) ?_
    · rw [trigger, map_sub]
    · rw [(u.body.rig_transfer a).cl, ← map_sub, ← map_sub]
      exact GD.weak_pull _ pad
  | @approx X b J M w _ ih =>
    have c := tab_continuous _ (u.paid.honest X) b J M
    obtain ⟨x, p, lt⟩ : ∃ x : ℝ, 0 < x ∧ tab (u.ledger.crop X) b (J + x • M) < ω :=
      Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and self_mem_nhdsWithin
        (c.continuousWithinAt.eventually (gt_mem_nhds (by simpa using money))))
    refine ih x p lt trigger ok ?_
    rw [add_sub_right_comm]
    exact add_mem pad (X.farm.special.gd.weak.smul_mem p.le w)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch
