module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ReindexedProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagResolution
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.LayerErrors

/-!
# Combining: stability and moves

Using ApproximateFlagImage.push_one to handle coordinates. Nearby version
also via heights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

namespace Station

variable {Ω I : Type} [Digit] [ThermalInput] [StateSpace.DialLaw]
  [Fintype I] [DecidableEq I]
  {B : Batch Ω} [B.VanishingBatch] {t : Therm} {S : Station B t} {P : PairGauge}
  {σ : ℕ → ℝ} {ξ : Splits} {C : ℝ} {X Y : Pack B.U I}

namespace TiltedLaw

omit [StateSpace.DialLaw] in
lemma slot_le (v : S.TiltedLaw I C) (q : Generic S.K S.N S.W ξ)
    (s) {F G} (hf : Fits S.N F) (hg : Fits S.N G)
    {r} (w : ApproximateFlagImage S.K ξ C r F G 1) :
    S.face s F ⊓ S.slot I ξ r ≤ S.face s G ⊓ S.slot I ξ r := by
  refine le_inf ?_ inf_le_right
  fin_cases r
  · exact inf_le_left.trans (v.whole s hf hg ξ w)
  · let ζ := Splits.single ξ.s ξ.pos_s ξ.lt
    have z : S.face s F ⊓ _ ≤ _ := v.dormant s hf hg (ξ := ζ) (calm_s q) w
    exact (inf_le_inf le_rfl inf_le_right).trans z
  · exact v.dormant s hf hg (calm_a q) w

omit [StateSpace.DialLaw] in
lemma hover (v : S.TiltedLaw I C) (q : Generic S.K S.N S.W ξ)
    (hx : X.Valid S.N) (hy : Y.Valid S.N) (hw : X.wt = Y.wt)
    (h : ∀ r, ApproximateFlagImage S.K ξ C r (X.flag r) (Y.flag r) 1) :
    (S.assignedFlags ξ).state X ≤ (S.assignedFlags ξ).state Y := by
  have slot (r) : ApproximateFlagImage S.K ξ C r (S.spun X r) (S.spun Y r) 1 := by
    rw [spun, spun, hw]
    apply (h r).push_one (matUnit (tilt_unit ..)) (mild_tilt_inv S.K Y.wt)
    rw [nonsing_inv_nonsing_inv _ (tilt_det ..)]
    exact mild_tilt _ _
  have face (r) := v.slot_le q .plus (spun_fits hx r) (spun_fits hy r) (slot r)
  have flash : S.flash ξ (S.spun X) ≤ S.flash ξ (S.spun Y) :=
    sup_le_sup (sup_le_sup (face 0) (face 1)) (face 2)
  rw [state_eq, state_eq, hw]
  exact (actByGerm _).monotone (sup_le_sup flash (conj_le_conj.mpr flash))

end TiltedLaw

namespace Pitched
variable (p : S.Pitched P σ) (q : Generic S.K S.N S.W ξ)
include p q

lemma eq_of_heights (hx : X.Valid S.N) (hy : Y.Valid S.N) (hw : X.wt = Y.wt)
    (le : (S.assignedFlags ξ).state X ≤ (S.assignedFlags ξ).state Y)
    (e : ∀ r, ht (X.flag r) = ht (Y.flag r)) :
    (S.assignedFlags ξ).state X = (S.assignedFlags ξ).state Y := by
  have hh (r) : ht (S.spun X r) = ht (S.spun Y r) :=
    (ht_push (matUnit (tilt_unit ..)) (hx r).finite).trans
      ((e r).trans (ht_push (matUnit (tilt_unit ..)) (hy r).finite).symm)
  rw [state_eq, state_eq, hw] at le ⊢
  refine congrArg (actByGerm (tilt S.K Y.wt)) ?_
  refine eq_of_length_le ((actByGerm _).le_iff_le.mp le) ?_
  suffices S.reachHt (S.flame ξ (S.spun X)) = S.reachHt (S.flame ξ (S.spun Y)) from
    (sub_left_inj.mp this).ge
  rw [p.reach_flame q (spun_fits hx), p.reach_flame q (spun_fits hy)]
  simp_rw [hh]

lemma mobile_of (v : ∀ (I : Type) [Fintype I] [DecidableEq I], S.TiltedLaw I C) :
    (S.assignedFlags ξ).Mobile S.K S.N ξ C where
  hover hx hy hw h := (v _).hover q hx hy hw h
  stable hx hy hw _ lt h :=
    p.eq_of_heights q hx hy hw ((v _).hover q hx hy hw fun r => (h r).hover lt)
      fun r => (h r).ht (hx r) (hy r)
  move g hx _ hu r f sm rev :=
    (jack_flicker hu _).symm.trans (p.change_map hx hu r f sm rev)
  pair {I J} _ _ _ _ hx hy := by
    classical
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    exact p.state_pair hx hy

lemma mobile [Direct] : (S.assignedFlags ξ).Mobile S.K S.N ξ (nonnegativeSpeed σ) :=
  p.mobile_of q (fun _ _ _ => p.fog)

end Pitched

/-! ## Reading meets and joins -/

namespace Ready
variable (p : S.Ready P σ) (q : Generic S.K S.N S.W ξ)
include p q

omit [DecidableEq I] in
lemma slot_join {x y : ComplexBand B t I} (hx : S.Inside x) (hy : S.Inside y) (r) :
    (x ⊔ y) ⊓ S.slot I ξ r = (x ⊓ S.slot I ξ r) ⊔ (y ⊓ S.slot I ξ r) := by
  fin_cases r
  · exact ((p.prism_s q).proj_sup hx hy).1
  · change _ ⊓ (_ ⊓ _) = (_ ⊓ (_ ⊓ _)) ⊔ (_ ⊓ (_ ⊓ _))
    rw [← inf_assoc, ← inf_assoc x, ← inf_assoc y, ((p.prism_a q).proj_sup hx hy).1]
    exact ((p.prism_s q).proj_sup (hx.inf (p.bulb_in _)) (hy.inf (p.bulb_in _))).2
  · exact ((p.prism_a q).proj_sup hx hy).2

omit [DecidableEq I] in
lemma slot_ext {x y : ComplexBand B t I} (hx : S.Inside x) (hy : S.Inside y)
    (e : ∀ r, x ⊓ S.slot I ξ r = y ⊓ S.slot I ξ r) : x = y := by
  rw [← (p.mosaic q).uniform hx, ← (p.mosaic q).uniform hy]
  dsimp only [combine]
  rw [e 0, e 1, e 2]

lemma slot_reads (r) {F G : Tape _ I} (hf : Fits S.N F) (hg : Fits S.N G)
    {A d e} (a : Shows F d A) (c : Shows G e A)
    (sm : Thin S.K ξ r A) (rev : Thin S.K ξ r A⁻¹) :
    Reads (fun H => S.face .plus H ⊓ S.slot I ξ r) F G := by
  obtain ⟨T,m,hm,f,g⟩ := sm.common rev
  fin_cases r <;> obtain ⟨ht,rfl⟩ := hm
  · exact JointLaw.ray_reads ⟨p, calm_s q, ht⟩ .plus hf hg ⟨a.unit,f,g⟩ a c
  · have ray := JointLaw.ray_reads ⟨p, calm_a q, ht⟩ .plus hf hg ⟨a.unit,f,g⟩ a c
    have h := ray.project (((p.prism_s q).proj_sup (p.ray_lit _ hf).toInside
      (p.ray_lit _ hg).toInside).2)
    simp only [Station.ray, inf_assoc] at h
    exact h
  · subst T
    have h : Reads (S.face .plus) F G := p.meet_join _ hf hg ⟨a.unit,f,g⟩ a c
    exact h.project (p.slot_join q (p.facets.axis _ hf).1 (p.facets.axis _ hg).1 _)

variable {F G : Fin 3 → Tape (UltraGerm B.U ℂ) I}

lemma flash_slot (hf : ∀ r, Fits S.N (F r)) (r) :
    S.flash ξ F ⊓ S.slot I ξ r = S.face .plus (F r) ⊓ S.slot I ξ r :=
  (p.mosaic q).select (fun r => (p.facets.axis _ (hf r)).1) r

lemma flame_reads (hf : ∀ r, Fits S.N (F r)) (hg : ∀ r, Fits S.N (G r))
    (h : ∀ r, Reads (fun H => S.face .plus H ⊓ S.slot I ξ r) (F r) (G r)) :
    Reads (S.flame ξ) F G := by
  have low : ∀ r, Fits S.N ((F ⊓ G) r) := fun r => (hf r).inf (hg r)
  have high : ∀ r, Fits S.N ((F ⊔ G) r) := fun r => (hf r).sup (hg r)
  have flash : Reads (S.flash ξ) F G := by
    refine ⟨p.slot_ext q (p.flash_in low) ((p.flash_in hf).inf (p.flash_in hg)) (fun r => ?_),
      p.slot_ext q (p.flash_in high) ((p.flash_in hf).sup (p.flash_in hg)) (fun r => ?_)⟩
    · rw [p.flash_slot q low, Pi.inf_apply]
      calc
        _ = _ := (h r).1
        _ = _ := by
          beta_reduce
          rw [← p.flash_slot q hf r, ← p.flash_slot q hg r, inf_inf_inf_comm, inf_idem]
    · rw [p.flash_slot q high, p.slot_join q (p.flash_in hf) (p.flash_in hg),
        p.flash_slot q hf, p.flash_slot q hg]
      exact (h r).2
  unfold Reads flame
  rw [flash.1, flash.2, conj_inf, conj_sup]
  have f := p.flash_pole (ξ := ξ) hf
  have g := p.flash_pole (ξ := ξ) hg
  exact ⟨(p.shard.inf f (p.pole_mirror f) g (p.pole_mirror g)).symm, sup_sup_sup_comm ..⟩

lemma spun_reads (hx : X.Valid S.N) (hy : Y.Valid S.N) (hw : X.wt = Y.wt)
    (h : ∀ r, Joint S.K ξ r X.wt (X.flag r) (Y.flag r)) :
    Reads (S.flame ξ) (S.spun X) (S.spun Y) := by
  refine p.flame_reads q (spun_fits hx) (spun_fits hy) fun r => ?_
  unfold spun
  rw [← hw]
  obtain ⟨A,_,_,a,c,sm,rev⟩ := h r
  have u := matUnit (tilt_unit S.K X.wt)
  refine p.slot_reads q r ((hx r).push u) ((hy r).push u) (a.push u) (c.push u) sm ?_
  rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (tilt_det ..)]
  exact rev

lemma state_reads (hx : X.Valid S.N) (hy : Y.Valid S.N) (hw : X.wt = Y.wt)
    (h : ∀ r, Joint S.K ξ r X.wt (X.flag r) (Y.flag r)) :
    let f := (S.assignedFlags ξ).state (I := I)
    f X ⊓ f Y = f (X.low Y) ∧ f X ⊔ f Y = f (X.high Y) := by
  have low : S.spun (X.low Y) = S.spun X ⊓ S.spun Y := by
    funext
    simp only [spun, Pack.low, Pi.inf_apply, hw, push_inf (matUnit (tilt_unit S.K Y.wt))]
  have high : S.spun (X.high Y) = S.spun X ⊔ S.spun Y := by
    funext
    simp only [spun, Pack.high, Pi.sup_apply, hw, push_sup]
  obtain ⟨a,c⟩ := p.spun_reads q hx hy hw h
  dsimp only
  rw [state_eq, state_eq, state_eq, state_eq, low, high, a, c, ← hw,
    ← OrderIso.map_inf, ← OrderIso.map_sup]
  exact ⟨rfl,rfl⟩

end Ready

namespace Pitched
variable (p : S.Pitched P σ)
include p

omit [StateSpace.DialLaw] in
lemma state_between (hx : X.Valid S.N) (ξ) :
    (S.assignedFlags ξ).state X ∈ Set.Icc (actByGerm (tilt S.K X.wt) (S.bottom I))
      (actByGerm (tilt S.K X.wt) (S.top I)) := by
  have h := p.flame_in (ξ := ξ) (spun_fits hx)
  rw [state_eq]
  exact ⟨(actByGerm _).monotone h.lo, (actByGerm _).monotone h.hi⟩

omit [StateSpace.DialLaw] in
lemma tilt_resolved {w : I → ℤ} {M} (b : InScale M w) {H} (wide : Wide B S.N M H) :
    (actByGerm (tilt S.K w) (S.bottom I)).Resolved (actByGerm (tilt S.K w) (S.top I)) H := by
  rw [← gauge_factor, gauge, jack_flicker (ComparableFrames.unrounded S.K w).unit,
    jack_flicker (ComparableFrames.unrounded S.K w).unit]
  exact p.retains (ComparableFrames.unrounded ..) b wide

variable (q : Generic S.K S.N S.W ξ)
include q

lemma obj_reads (hx : X.Valid S.N) (hy : Y.Valid S.N) (hw : X.wt = Y.wt)
    (h : ∀ r, Joint S.K ξ r X.wt (X.flag r) (Y.flag r))
    {M H} (b : InScale M X.wt) (wide : Wide B S.N M H) :
    let f := (S.assignedFlags ξ).obj (I := I) H
    f X ⊓ f Y = f (X.low Y) ∧ f X ⊔ f Y = f (X.high Y) := by
  obtain ⟨a,c⟩ := p.state_reads q hx hy hw h
  have l := p.state_between hx ξ
  have r := p.state_between hy ξ
  rw [← hw] at r
  have e := p.tilt_resolved b wide
  dsimp only [Lamp.obj]
  rw [← a, ← c, e.inf l r, e.sup l r]
  exact ⟨rfl,rfl⟩

lemma fuses : (S.assignedFlags ξ).PreservesFlagLattice S.K S.N ξ where
  meet hx hy hw h := (p.state_reads q hx hy hw h).1
  join hx hy hw h := (p.state_reads q hx hy hw h).2
  meet_obj hx hy hw h _ _ b wide := (p.obj_reads q hx hy hw h b wide).1
  join_obj hx hy hw h _ _ b wide := (p.obj_reads q hx hy hw h b wide).2

end Pitched
end Station
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
