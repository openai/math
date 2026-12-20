/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Fall

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
set_option synthInstance.maxSize 4096
variable {z : Archive} [z.Ukulele]

variable {I : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X Y : z.Z.Pt}

variable {s : Rod z.E} {q : ℝˢ}

theorem Resonates.costs_toot (r : z.Resonates g P X) (v : Slant I)
    (f : Fine z.E g q) (m : ∀ b i, g.Mod (P.factor q i * v b i)) :
    r.Costs (z.toot X (P.rod v) q)
      (fun b i j => (P.factor q i * v b i) * (P.factor q j * v b j)) := by
  have := r.ready.small.finite
  let k := peak z.E q 0
  let C := octave z.E k
  have eq (b i) :
      P.factor (octaveRate z.E q k) i * timesRow C v b i = P.factor q i * v b i := by
    rw [Pool.factor, Pool.factor, timesRow_cast]
    have p : 0 < (C:ℝˢ) := by unfold C; trop
    have e : hsqrt (octaveRate z.E q k) = hsqrt q * C := by
      change hsqrt (q * (C:ℝˢ)^2) = _
      have qpos := f.1
      standardize with p qpos; rw [Real.sqrt_mul qpos.le, Real.sqrt_sq p.le]
    rw [e]
    field_simp
  unfold toot up
  rw [← P.rod_timesRow]
  refine (r.costs_peep _ (priced_basic _ _) f.peak_fine ?_).atMatrix ?_
  · intro b i; rw [eq]; exact m b i
  · intro b i j; rw [eq,eq]; trop

theorem Guarded.transport (g : z.Guarded X s q)
    (h : ∀ (d : ℕˢ) i, ifst i = d • s → z.harp.note i Y = z.harp.note i X) :
    z.Guarded Y s q ∧ z.toot Y s q = z.toot X s q := by
  have one : (1 : ℕˢ) • s = s := by standardize; simp
  have taps (d : ℕˢ) (r : ℝˢ) (i : Hy Bool) :
      z.tap (d • s) r i Y = z.tap (d • s) r i X := by
    unfold tap peep
    rw [Loss.rsum_apply (by legal),Loss.rsum_apply (by legal)]
    focus_sum
    intro j
    unfold chirp
    split; swap; · rfl
    have e := h (octave z.E (hval j) * d) (probeNote (up (d • s) (hval j)) i) (by
      unfold up; standardize; exact (mul_smul ..).symm)
    simp only [harp_note_apply, noteLine_probe, offset_probe, Scale.res_zero,neg_zero] at e
    rw [ping, Loss.smul_apply,Loss.smul_apply,Loss.owe_apply,Loss.owe_apply,
      min_self,e]
  have le : z.leash s Y = z.leash s X := by
    rw [leash_apply,leash_apply]
    focus_sum
    intro i; exact h 1 _ (by rw [one]; standardize; rfl)
  refine ⟨⟨g.fine,by rw [le]; exact g.leash,fun i => ?_⟩,?_⟩
  · rw [← one,taps,one]; exact g.taps i
  · unfold toot up; rw [taps]

def bite (z : Archive) [z.Ukulele] (s : Rod z.E) (i : Bool) (X) :=
  z.noise (probeLine s (basicPick z.E (std i))) X X

theorem bite_price (z : Archive) [z.Ukulele] (s : Rod z.E) (i : Bool) (X)
    {q : ℝˢ} (l : Literal z.E q) :
    z.tap s q (std i) X = topS.res ((2*q)⁻¹) * z.bite s i X := by
  rw [tap,peep_literal _ _ _ l,
    z.ping_noise ((priced_basic _ _).vivid _) (by trop) (by trop)]
  rfl

theorem PaidTap.bite_mod (p : z.PaidTap X s q) (i : Bool) {j : ℕˢ}
    (d : j ≤ depthN z.E) (a : EmitAt z.E q 0 j) :
    gS.Mod ((z.bite (up s j) i X).val / octaveTotal z.E q 0) := by
  obtain ⟨r,rfl⟩ := asRung z.E d
  have le : z.tap (up s (hval r)) (octaveTotal z.E q 0) (std i) X ≤
      z.tap s q (std i) X := by
    have b := (z.part_chirp s (priced_basic z.E (std i)) q r).le X
    rw [chirp,ite_eq_left a] at b
    rw [tap,peep_literal _ _ _ p.fine.literal_total]; exact b
  have nn := (z.tap (up s (hval r)) (octaveTotal z.E q 0) (std i)).nonneg X
  rw [bite_price _ _ _ _ p.fine.literal_total] at le nn
  rtrop only [le,nn,p.fine.literal_total,p.taps i]

theorem PaidTap.price (p : z.PaidTap X s q) :
    gS.Mod (z.toot X s q) ∧ 0 ≤ₐ[gS.v] z.toot X s q := by
  constructor
  · rw [toot,bite_price _ _ _ _ (literal_peak _ p.fine.floor _)]
    rtrop [p.bite_mod false (peak_le ..) (emit_peak ..), literal_peak _ p.fine.floor 0,
      octaveTotal_upper z.E q 0, p.fine.peak_fine, p.fine.total, p.fine]
  · unfold toot; rtrop

theorem Guarded.price (p : z.Guarded X s q) :
    gS.Mod (z.toot X s q) ∧ 0 ≤ₐ[gS.v] z.toot X s q :=
  p.paid.price

/-- Single-axis leakage, no dew variables. -/
theorem static_erosion [z.RichHarp] {c : ToneSpace z.E ⟶ᵢ I} {k : ℕˢ} {u}
    (mild : z.Mellow c X) (fits : X.Fits gS) (p : z.PaidTap X s q)
    (v : Voucher c s 0 k 0 0 0 u) (w : Vivid u) (d : gS.Mod (k*q)) :
    (z.noise u X X).val ≤ₐ[gS.v] k*q*z.toot X s q := by
  have zero : z.PaidTap X 0 (octaveTotal z.E q 0) := by
    refine ⟨p.fine.total, fun i => ?_⟩
    rw [bite_price _ _ _ _ p.fine.literal_total,bite]
    rw [(mild.transmits (dyed_probe_zero _ _) (basic_blue _ _ |>.soft _)).noise,mul_zero]
    rtrop
  have hz : ((0:ℕˢ):ℝˢ) = 0 := by standardize; simp
  have t := z.sharp_erosion mild fits p zero (.inl ⟨rfl,rfl⟩) v w d (by rw [hz]; trop) (by rw [hz]; trop) (by rw [hz]; trop)
  rwa [show ((0:ℕˢ):ℝˢ) = 0 by standardize; simp, sub_self,zero_div,Scale.res_zero,
    Pt.shift_zero,zero_mul,zero_mul,mul_zero,add_zero] at t

end OAI.NumberTheory.RankCircuits.Archive
