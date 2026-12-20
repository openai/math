/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Dyadic
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.RankCircuits.Flags.Near
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open ScaleSeq Square NSA Growth Igneous Harp Arena Dynamo
set_option synthInstance.maxSize 4096
variable {z : Archive} [z.Ukulele]

theorem mute_le_noise {L} (m : Loss.Mute z.sounds L)
    {u} (a : Vivid u) (X) :
    let Y := L.prox .unary (fun _ => X)
    z.noise u Y Y ≤ z.noise u X X := by
  have r := z.mutual_prox (z.mute_owe a 0) m .unary (fun _ => X)
  rw [Weights.E_const,Loss.owe_apply,Loss.owe_apply,min_self] at r
  dsimp only; rw [z.noise_sound a,z.noise_sound a]; exact r

@[trop_unfold] def Clear (a : ℝˢ) : Prop :=
  0 < a ∧ gS.Tiny a ∧ topS.Mod a⁻¹

private theorem span_choice {D b : topS.R} (tiny : gS.Tiny D.val) (mod : gS.Mod b.val) :
    ∃ (r : Span) (a : ℝˢ), Clear a ∧
      2*b ≤ topS.res r.endpt * topS.res a ∧
      gS.Tiny ((topS.res r.n * (topS.res r.endpt * D)).val) := by
  let y := (hsqrt (hsqrt (max |D.val| topS.v⁻¹)))⁻¹
  have low : 1 ≤ y := by unfold y; trop
  obtain ⟨n,le,lt⟩ :
      ∃ n : ℕˢ, ((2^n : ℕˢ) : ℝˢ) ≤ y ∧ y < ((2^n : ℕˢ) : ℝˢ)*2 := by
    standardize with low
    obtain ⟨n,h,g⟩ := exists_nat_pow_near low (show (1:ℝ)<2 by norm_num)
    refine ⟨n,?_,?_⟩
    · simpa using h
    · simpa [pow_succ] using g
  let r : Span := ⟨n, by trop +zetaDelta⟩
  have le' : (r.endpt : ℝˢ) ≤ y := le
  have lt' : y < (r.endpt : ℝˢ)*2 := lt
  unfold y at le' lt'
  have rn := r.le
  have nr : (r.n : ℝˢ) ≤ r.endpt := by standardize with rn; exact_mod_cast rn
  exact ⟨r, hsqrt (r.endpt : ℝˢ)⁻¹, by rtrop⟩

open Tally

variable {I C : NSA.Obj.{0}} {x : Book z.E I} {P : z.Z.Pt}
  {c : ToneSpace z.E ⟶ᵢ C}

private theorem envelope [gS.Small I] (f : I → topS.R)
    (h : ∀ i, gS.Tiny (f i).val) (l : Legal f := by legal) :
    ∃ D : topS.R, gS.Tiny D.val ∧ ∀ i, f i ≤ D := by
  by_cases a : Nonempty I
  · obtain ⟨i,r⟩ := l.exists_max
    exact ⟨f i,h i,r⟩
  exact ⟨0,by rtrop,fun i => (a ⟨i⟩).elim⟩

omit [z.Ukulele] in
private theorem close {L : Loss z.Z} (tiny : gS.Tiny (L P).val) :
    P.Near gS (L.prox .unary (fun _ => P)) := by
  have d := L.prox_le .unary (fun _ => P) P
  rw [fid_diag,fid_diag,Pt.d_self] at d
  have b : ((L.prox .unary (fun _ => P)).d P)^2 ≤ 2*L P := by cash
  apply Pt.Near.symm
  rtrop

/-- Raise a low batch of tiny offset debts to exact transmission,
allowing a tiny positive clearance. -/
theorem retune (mild : z.Mellow c P) (fits : P.Fits gS)
    [sm : gS.Small I] (v : ∀ i, Vivid (x i))
    (t : I → topS.R) (nn : ∀ i, 0 ≤ t i)
    (tiny : ∀ i, gS.Tiny (z.noise (x i) P (P.shift (t i))).val)
    (lt : Legal t := by legal) :
    ∃ (Y : z.Z.Pt) (a : ℝˢ), Clear a ∧ P.Near gS Y ∧ z.Mellow c Y ∧
      (∀ i, z.Transmits (x i) Y (Y.shift (t i + topS.res a))) ∧
      ∀ u, Vivid u → z.noise u Y Y ≤ z.noise u P P := by
  have tall : topS.Small I := sm.mono (by trop)
  obtain ⟨b,hb,mb,box⟩ : ∃ b : topS.R, 0 < b ∧ gS.Mod b.val ∧ P.box b := by
    obtain ⟨r,m,h⟩ := fits
    exact ⟨max r 1,by rtrop,by rtrop,h.mono (le_max_left ..)⟩
  obtain ⟨D,d,e⟩ := envelope (fun i => z.noise (x i) P (P.shift (t i))) tiny
  obtain ⟨r,a,clr,far,cost⟩ := span_choice d mb
  have ha : 0 ≤ topS.res a := by rtrop
  let s (i) := t i + topS.res a
  have ls : Legal s := by unfold s; legal
  have ns (i) : 0 ≤ s i := add_nonneg (nn i) ha
  let f (i) := z.dyads r (x i) (s i)
  have lf : Legal f := by unfold f; legal
  have mf (i) : Loss.Mute z.sounds (f i) := z.mute_dyads r (v i) _
  let L := (4*b) • Loss.rsum f
  have ml : Loss.Mute z.sounds L := (Loss.Mute.rsum mf).smul _
  let Y := L.prox .unary (fun _ => P)
  have en : 0 ≤ topS.res r.endpt := by rtrop [r.mod]
  have rn : 0 ≤ topS.res r.n := by rtrop [r.n_mod]
  refine ⟨Y,a,clr, close ?_, Mellow.prox ml _ (fun _ => mild),
    fun i => ?_,fun u hu => mute_le_noise ml hu P⟩
  · unfold L
    rw [Loss.smul_apply]
    have bd : Loss.rsum f P ≤
        topS.res (hcard I) * (topS.res r.n * (topS.res r.endpt * D)) := by
      rw [Loss.rsum_apply lf,← Scale.sum_const]
      focus_sum
      intro i
      exact (z.dyads_pay r (v i) (ns i) P).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((z.noise_mono _ le_rfl (Pt.shift_mono le_rfl (le_add_of_nonneg_right ha))).trans
            (e i)) en) rn)
    rtrop only [bd,(Loss.rsum f).nonneg P,cost,sm.mod,tall.mod,mb]
  · exact z.dyads_enforce r (v i) (ns i)
      (far.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nn i)) en))
      ((Loss.part_rsum mf lf i).smul (4*b)) (by cash) le_rfl hb.le _ (fun _ => box)

end OAI.NumberTheory.RankCircuits.Archive
