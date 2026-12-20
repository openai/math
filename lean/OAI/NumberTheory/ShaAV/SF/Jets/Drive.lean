module

public import OAI.NumberTheory.ShaAV.SF.Jets.Pricing
public import OAI.NumberTheory.ShaFiniteness.Jets.Drive

/- Modified from ShaFiniteness.Jets.Drive; see also credits in ShaFiniteness. -/

/-!
## Eligibility and cost of forward transfers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC NSA Pas Classical

lemma wheel_ndV (u : ParamV) : (wheelV u).Nodup := by
  rw [wheelV, List.nodup_cons]
  exact ⟨by simp, (List.nodup_finRange _).map (by simp [Function.Injective])⟩

lemma wheel_lengthV (u : ParamV) : (wheelV u).length = u.cap+1 := by simp [wheelV]

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}

lemma shift_commuteV (l : LayoutV u M) (f g) : Commute (l.shift f) (l.shift g) := by
  rw [Commute,SemiconjBy,← l.shift_add,← l.shift_add,add_comm]

namespace WorkshopV

variable (W : WorkshopV D s) (F : Raw.Factory D.arena) (l : LayoutV u M) (S : SwitchV D.arena M)

lemma bend_bend (i j) : Commute (W.bend l S i) (W.bend l S j) := by
  rw [Commute, SemiconjBy]
  simp only [bend,twistV,Op.inflate_control,Op.control_mul]
  apply congrArg Op.control
  standardize
  funext
  simp only [Function.comp_apply, SwitchV.gatesV,gatesV]
  exact (shift_commuteV l _ _).eq

lemma shift_bend (i) (f : M → u.Γ) : Commute (Op.gate (l.shift f)) (W.bend l S i) := by
  rw [Commute, SemiconjBy, ← Op.control_const]
  simp only [bend,twistV,Op.inflate_control,Op.control_mul]
  apply congrArg Op.control
  standardize
  funext
  simp only [Function.comp_apply, SwitchV.gatesV,gatesV]
  exact (shift_commuteV l _ _).eq

lemma bend_station (i) : OnPort (W.station i) (W.bend l S i) := ⟨_,rfl⟩

lemma raw_bend {i j} (hne : i ≠ j) (P a) :
    Commute (W.raw F i P a) (W.bend l S j) :=
  (W.raw_on ..).commute (W.raw_pure ..) (W.bend_station ..) (W.orth_both hne.symm).symm

lemma bend_term {i j} (hne : i ≠ j) (P a) :
    Commute (W.bend l S i) (W.term F l S j P a) :=
  let h := W.bend_bend l S i j
  ((inverseR h).mul_right (W.raw_bend F l S hne.symm P a).symm).mul_right h

/-- We only need commutation with a term that hasn't begun its path. -/
lemma center_term {i j} (hne : i ≠ j) {P} (hp : (F.table i).Site P) (Q a) :
    Commute (W.term F l S i P (F.quiet i)) (W.term F l S j Q a) :=
  let h := W.bend_term F l S hne Q a
  let k := W.raw_bend F l S hne P (F.quiet i)
  let g := (W.raw_station F i hp).commute (W.raw_pure ..) (W.raw_on F j Q a) (W.orth_both hne)
  ((inverseL h).mul_left (((inverseR k).mul_right g).mul_right k)).mul_left h

lemma term_supported (i P a) : (W.term F l S i P a).Supported l.safe := by
  have h : (W.bend l S i).Supported l.safe := by
    rw [bend_eq]
    apply Arch.FrameV.bend_supported
    intro
    simp only [SwitchV.gatesV,gatesV]
    exact l.mark_shift _
  exact (h.inverse.mul_subgroup ((W.raw_pure ..).supported_subgroup l.safe)).mul_subgroup h

private lemma eligible_of {safe : Subgroup Gate} {X : D.script.R} (hs : X.Supported safe)
    {L R C : D.script.R} (hl : TwoWay D.n L) (hr : TwoWay D.n R)
    (hc : C.Rat D.n) (hp : C.Pure) (hu : IsUnit C) (e : X = L*C*R) :
    Eligible D.n safe X :=
  ⟨e.symm ▸ (hl.1.mul hu).mul hr.1, e.symm ▸ (hl.2.1.mul hc).mul hr.2.1,
    hs,hs.inverse, _,_,_,hl,hr,hc,hp,hu,e⟩

variable {P : u.Index → D.arena.Zone} (hP : ∀ i, (F.table i).Site (P i))
include hP

lemma eligible (σ) (a) : Eligible D.n l.safe (W.ride F l S σ P a) := by
  let π := (permV D l σ)⁻¹
  let U := wheelV u
  have hπ : π ∈ l.safe := by
    apply l.safe.inv_mem
    unfold permV
    split
    · exact l.mark_perm _
    · exact l.mark_dummyGate
  have hs : (W.ride F l S σ P a).Supported l.safe :=
    (run_closed (p := fun x : D.script.R => x.Supported l.safe)
      (Op.pure_one.supported_subgroup l.safe)
      Op.Supported.mul_subgroup
      (fun i => W.term_supported F l S i (P i) (a i))).mul_subgroup
      ((Op.supported_gate π).mono (Set.singleton_subset_iff.mpr hπ))
  let left i := Ring.inverse (W.bend l S i)
  let center i := W.raw F i (P i) (a i)
  have hL : TwoWay D.n (run U left) := by
    refine run_closed TwoWay.one TwoWay.mul (fun i => ?_)
    unfold left; rw [bend_eq,Arch.FrameV.bend_inverse]
    exact Arch.FrameV.bend_twoWay ..
  have hR : TwoWay D.n (run U (W.bend l S)) := by
    refine run_closed TwoWay.one TwoWay.mul (fun i => ?_)
    rw [bend_eq]
    exact Arch.FrameV.bend_twoWay ..
  refine eligible_of hs hL (hR.mul (TwoWay.gate π)) (C := run U center) ?_ ?_ ?_ ?_
  · exact run_closed Op.rat_one Op.Rat.mul (fun i => W.raw_rat F i (hP i) (a i))
  · exact run_closed Op.pure_one Op.Pure.mul (fun i => W.raw_pure ..)
  · exact run_closed isUnit_one IsUnit.mul (fun i => W.raw_unit F i _ (hP i))
  rw [← mul_assoc, ← run_mul (wheel_ndV u), ← run_mul (wheel_ndV u)]
  · rfl
  · exact fun _ _ h => (inverseR (W.bend_bend ..)).mul_right (W.raw_bend F l S h.symm _ _).symm
  · exact fun _ _ h => inverseR (W.raw_bend F l S h _ _)

lemma onPool (σ) : OnPort W.pool (W.ride F l S σ P F.quiet) := by
  refine OnPort.mul (run_closed OnPort.one OnPort.mul (fun i => ?_)) (OnPort.gate _)
  apply OnPort.larger (q' := PoolV.port _ _ _ i)
  rw [term,bend_inv]
  refine (OnPort.mul ⟨_,rfl⟩ (W.raw_station F i (hP i))).mul (W.bend_station ..)

omit hP

lemma idle (σ) (hz : ∀ i, S.z i σ = 0) :
    W.hub F l S σ = Op.gate ((permV D l σ)⁻¹) := by
  simp [hub,ride,hz,term_zero]

lemma clears (σ) :
    Clears D.n (s * u.X^39) (W.hub F l S σ) := by
  let f i := W.term F l S i (S.z i σ) (F.quiet i)
  have k (L : List (Fin u.cap)) :
      Clears D.n (L.length * (s / u.cap)) (run (L.map some) f) := by
    induction L with
    | nil => simpa using (Clears.free Op.good_one (Op.cost_one _) :
        Clears D.n _ (1 : D.script.R))
    | cons i L ih =>
      rw [List.map_cons,run_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
        add_comm,add_mul,one_mul]
      exact (W.term_clears F l S (some i) σ).mul ih
  change Clears _ _ (run (_ :: _) f * _)
  rw [run_cons]
  apply (((W.term_clears F l S none σ).mul (k (List.finRange _))).mul
    (Clears.free (Op.good_gate _) (Op.cost_gate ..))).mono
  rw [shareV,List.length_finRange]
  money only [W.pos]

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
