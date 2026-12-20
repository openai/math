module

public import OAI.NumberTheory.ShaAV.SF.Jets.Extras

/- Modified from ShaFiniteness.Jets.Finish; see also credits in ShaFiniteness. -/

/-!
## Torsion endpoint at the distinguished station

The product of drags is the twisted torsion transfer product with
a compensating gate shift. At the distinguished station we pay a
torsion test (between two pure spectator operators) for
the drag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

namespace WorkshopV

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena) (J : ArchKitV D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M)

def drag (i : u.Index) (t : u.Γ) : D.script.R :=
  W.term F l S i (F.tor i t) (F.quiet i) * Op.gate (l.shift (fun m => -(S.β i m • t)))

lemma shift_term (i P a f) : Commute (Op.gate (l.shift f)) (W.term F l S i P a) :=
  let h := W.shift_bend l S i f
  ((inverseR h).mul_right ((W.raw_pure ..).commute _).symm).mul_right h

private lemma shift_sum (f : u.Index → M → u.Γ) :
    (Op.gate (l.shift (fun m => -(∑ i, f i m))) : D.script.R) =
      run (wheelV u) (fun i => Op.gate (l.shift (fun m => -(f i m)))) := by
  have h : (wheelV u).toFinset = Finset.univ := by ext i; cases i <;> simp [wheelV]
  rw [← h]
  clear h
  have nd := wheel_ndV u
  generalize wheelV u = L at nd ⊢
  induction L with
  | nil => simp; change Op.gate (l.shift 0) = _; simp
  | cons i L ih =>
    rw [List.nodup_cons] at nd
    rw [List.toFinset_cons,run_cons,← ih nd.2, ← Op.gate_mul, ← l.shift_add]
    refine congrArg (Op.gate ∘ l.shift) (funext fun m => ?_)
    rw [Finset.sum_insert (by simpa using nd.1),neg_add]; rfl

lemma final_drag (σ) (t : u.Index → u.Γ) :
    W.ride F l S σ (fun i => F.tor i (t i)) F.quiet *
      Op.gate (permV D l σ) *
      Op.gate (l.shift (fun m => -(∑ i, S.β i m • t i))) =
        run (wheelV u) (fun i => W.drag F l S i (t i)) := by
  unfold ride drag
  rw [mul_assoc _ (Op.gate ((permV D l σ)⁻¹)), ← Op.gate_mul, inv_mul_cancel, Op.gate_one, mul_one,
    shift_sum (f := fun i m => S.β i m • t i),run_mul (wheel_ndV u)]
  · rfl
  exact fun _ _ _ => W.shift_term ..

private abbrev FOp (D : ActDataV u) (s : ℝ) :=
  HMatrix (StationV u D.n s none) (StationV u D.n s none) D.K

@[internal] private def FM (c : ℝ) (B : FOp D s) : Prop :=
  ★[j := u.j D.n s none](Raw.Scaling (j * c) B)

private lemma fm_side {c B} (hb : FM (D := D) (s := s) c B) :
    Plain D.n W.pool (mount D.script (W.station none) B) ∧
      W.turn l S none (mount D.script (W.station none) B) =
        mount D.script (W.station none) B := by
  have hc : ((u.j D.n s none : ℝˢ) * std c) ≼ (D.n : ℝˢ) := by trop [(W.js none).bdd]
  have hp : Plain D.n (W.station none) (mount D.script (W.station none) B) := by
    refine mount_plain ?_ ?_ hc
    · standardize with hb; exact hb.tag
    · standardize with hb; exact hb.unit
  refine ⟨⟨hp.onPort.larger,hp.pure,hp.rat,hp.unit⟩,
    W.turn_fixed l S none mount_pure (fun _ _ _ h => ?_)⟩
  rw [mount_coeff h] at h
  standardize with hb h
  exact congrArg Prod.fst (by_contra fun ne => h (hb.diag ne))

@[internal] private def FMat (t : u.Γ) : FOp D s :=
  ★[j := u.j D.n s none](J.tor (u.lvl none) j t)

lemma drag_distinguished (t : u.Γ) :
    ∃ P Q, Plain D.n W.pool P ∧ Plain D.n W.pool Q ∧
      W.drag F l S none t = P * (Op.gate (l.shift (fun m => -(S.β none m • t))) *
        W.testF F.arch l (S.β none) t) * Q := by
  obtain ⟨c,h⟩ := (F.calibrated none).tor (Arch.fek_fitsV u W.pos).1
  obtain ⟨L,R,hL,hR,h⟩ :
      ∃ L R : FOp D s, FM c L ∧ FM c R ∧
        shaft F none (F.tor none t) = L * FMat F.arch t * R := by
    have hj := W.late none h
    standardize with hj
    exact hj t
  obtain ⟨sl,tl⟩ := fm_side W l S hL
  obtain ⟨sr,tr⟩ := fm_side W l S hR
  refine ⟨_,_,sl,sr,?_⟩
  rw [drag, ← (W.shift_term ..).eq,(sl.pure.commute _).left_comm, mul_assoc]
  congr 1
  rw [← tl, ← tr, ← W.turn_testF _ l S t, ← turn_raw, ← map_mul, ← map_mul]
  rw [show (W.frameF F.arch t).raw =
    mount D.script (W.station none) (FMat F.arch t) by
      rw [mount_apply]; change Op.inflate _ (ArchKitV.torOp ..) = _
      refine congrArg (Op.inflate _) ?_
      standardize; rfl,
    W.raw_center F none (F.site_t none t), h,map_mul,map_mul (mount ..)]

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
