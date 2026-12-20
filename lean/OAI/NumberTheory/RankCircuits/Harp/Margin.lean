/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Screen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {u : Query z.E I} {X Y : z.Z.Pt}
variable {w : ℝˢ}

open Pattern

abbrev Trials : ℕˢ := QN 1250000

theorem trial_mod : alto.Mod Trials := by unfold Trials; trop

instance : Nonempty (HFin Trials) := by
  have h : 0 < Trials := QN_pos _
  standardize with h; exact ⟨⟨0,h⟩⟩

omit [z.Ukulele] in
lemma safe_slot (v : Line z.E) {b} (lt : b < Trials) :
    z.Safe v (slot v b) := by
  refine ⟨slot_safe v b,slot_mod v ?_⟩
  have : 0 ≤ (b:ℝˢ) ∧ (b:ℝˢ) ≤ Trials := by
    standardize with lt; exact ⟨by positivity, by exact_mod_cast lt.le⟩
  trop only [this,trial_mod]

omit [z.Ukulele] in
private lemma test_count (p : BeatPrice g w) (cu : P.Clear g u) :
    ∃ n : ℕˢ, n ≤ Trials ∧ alto.Mod n ∧
      let amount := topS.res n * z.length u
      0 < amount ∧ g.Tiny amount.val ∧ g.Tiny (topS.res w / amount).val := by
  obtain ⟨n,lo,hi⟩ : ∃ n : ℕˢ, hsqrt w ≤ n * u.rate ∧ n * u.rate ≤ hsqrt w + u.rate := by
    have q := cu.fine.1
    standardize with q
    refine ⟨⌈Real.sqrt w / u.rate⌉₊,(div_le_iff₀ q).mp (Nat.le_ceil _),?_⟩
    apply (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le q.le).trans
    rw [add_mul,div_mul_cancel₀ _ q.ne',one_mul]
  have le : (n:ℝˢ) ≤ Trials := by unfold Trials; trop [cu.fine,cu.literal]
  refine ⟨n, ?_,by trop [cu.fine,cu.literal], ?_⟩
  · standardize with le; exact_mod_cast le
  · dsimp only; xrtrop [cu.fine,cu.literal]

/-- Lower bound on maximum marginal growth for one more query,
scaled by length: at least any predicted lower bound f on the price
at nearby flags. We work with a family of trial fractions
so numerous that if marginal growth were too low on each,
deviations would more than exhaust the budget for starting at Y
rather than X. -/
lemma margin (p : BeatPrice g w) (cu : P.Clear g u) (s : z.Stage g X)
    {f : topS.R} (fm : g.Mod f.val)
    (predict : ∀ W, X.Near g W → f ≤ₐ[g.v] z.plunk P u W)
    (base : X ≤ Y) (mod : g.Mod ((Y.tr - X.tr) / topS.res w).val)
    (m : topS.R)
    (cap : ∀ b, b < Trials →
      (Y ⊔ z.spit X (frac (P.line u) (slot (P.line u) b))).tr ≤ Y.tr + z.length u * m) :
    f ≤ₐ[g.v] m := by
  rcases le_total f m with e|e
  · rtrop only [e]
  obtain ⟨n,nt,nm,ap,tiny,long⟩ := z.test_count p cu
  have sn := Scale.small_hFin nm
  have := ipred_small sn
  have : topS.Small (HFin n) := sn.mono (by trop)
  let t : HFin n ⟶ᵢ ℕˢ := opack fun i => slot (P.line u) (hval i)
  have tv (i) : t i = slot (P.line u) (hval i) := by unfold t; standardize; rfl
  have lt (i : HFin n) : hval i < Trials := lt_of_lt_of_le (by standardize; exact i.isLt) nt
  have inj : Function.Injective (fun i => t i) := by
    intro i j h; change t i = t j at h; rw [tv,tv] at h
    have k := (slot_strict _).injective h
    standardize with k; exact Fin.ext k
  obtain ⟨W,r,left,right⟩ := z.screen_test s.gentle cu.soft (t:=t)
    (fun i => by rw [tv]; exact z.safe_slot _ (lt i)) inj base (d:=z.length u * m)
    (fun i => by rw [tv]; exact cap _ (lt i))
  let a := topS.res n * z.length u
  let r0 := Y.tr - X.tr
  rw [hcard_hFin,← mul_assoc] at left
  rw [hcard_hFin,← z.plunk_length cu,← mul_assoc,← mul_assoc] at right
  have h : g.Tiny r0.val := by rtrop +zetaDelta only [mod,p]
  have k : g.Tiny (r0/a).val := by
    rw [show r0/a = (r0/topS.res w) * (topS.res w / a)
      by rw [← mul_div_assoc,div_mul_cancel₀ _ (by rtrop only [p])]]
    rtrop +zetaDelta only [mod,long,p]
  have rise : Loss.Rise g z.sounds X W :=
    ⟨r,by xrtrop +zetaDelta only [p,left,r.tr,h,tiny,ap,fm,e]⟩
  have pr := predict W (rise.close s.fits)
  have z1 : z.plunk P u W ≤ r0/a + m := by
    apply (mul_le_mul_iff_right₀ (show 0 < a from ap)).mp
    rw [mul_add,mul_div_cancel₀ _ ap.ne']
    exact right
  xrtrop only [k,pr,z1,p]

end OAI.NumberTheory.RankCircuits.Archive
