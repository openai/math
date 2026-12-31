module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pin
public import OAI.NumberTheory.Langlands.WindowTight
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.MaskFiber
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pressure.PinPressure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

/-!
# Mask match by pressure from an unramified pin

Grow the age then pass to the neutral pin at x. It splits according
to the unramified mask s. The s-part lands in the original chamber's
s-window, through all sufficiently short durations, by pressure.
Thus the same splitting in the original quotient is cut out by the
neutral colors.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open ArithmeticIntersections TimeGroup
open scoped Ac

private theorem split_eq {V : Type} [Lattice V] [OrderTop V] [IsModularLattice V]
    [Ranked V] {s c all u v : V}
    (hu : u ≤ s) (hv : v ≤ c) (top : u ⊔ v = ⊤)
    (hs : all ≤ s) (hc : all ≤ c)
    (size : rk all + rk (⊤ : V) = rk s + rk c) :
    s = all ⊔ u := by
  have su : s ⊔ c = ⊤ := top_unique (top.ge.trans (sup_le_sup hu hv))
  have inf : all = s ⊓ c := by
    refine eq_of_le_of_rk_ge (le_inf hs hc) ?_
    rw [← Ranked.rk_sup_add_rk_inf s c, su] at size
    linarith only [size]
  refine le_antisymm ?_ (sup_le hs hu)
  have he := sup_inf_assoc_of_le v hu
  rw [top, top_inf_eq] at he
  conv_lhs => rw [he]
  rw [inf, sup_comm (s ⊓ c), inf_comm v]
  exact sup_le_sup le_rfl (inf_le_inf le_rfl hv)

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
    [T.Valid] [SecondCountableTopology T.K] {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}
    (hl : L.IsTape l)
variable [HavePin] [HaveLevelContact]
variable (p : Nat.Primes) (e : (B.compact (some p)).Eval)
variable {s : Set L.K} (hs : MeasurableSet s)
    (hi : ∀ z : L.Z, z • L.compactPt (some p) e = L.compactPt (some p) e →
      z.1 = 1 → ∀ k, k ∈ s ↔ k * z.2 ∈ s)
    {A C : Box r} (hb : A.band = C.band) (ha : A.age ≤ C.age)
    {d : ℝ} (hd : 0 ≤ d)
    (hv : d ≤ (C.age - A.age) * logPrime p * A.band.lower)
    {w : NNReal} (hw : C.mass ≤ w)

local notation "x" => L.compactPt (some p) e
local notation "P" => L.evalRead (some p) e d

omit [SecondCountableTopology T.K] [HavePin] in
private theorem per_eq :
    (Place.ratEquiv.symm (x).label).period = logPrime p := by
  have hp : (FinPlace.ratEquiv.symm p).p = p := FinPlace.ratEquiv.apply_symm_apply p
  rw [label_compactPt, Place.ratEquiv_symm_some, Place.finite_period, FinPlace.q_rat, hp]
  rfl

section
omit [B.Valid] [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K]
  [HavePin] [HaveLevelContact]

include hl in
private theorem short_band (A : Box r) : A.band.len < logPrime p :=
  (A.band.len_le.trans hl.tape.short).trans_lt (tapeBandwidth_lt_logPrime p)

private theorem pair_mass (A : Box r) :
    (A.bar hs).mass + (A.bar hs.compl).mass = A.mass := by
  rw [← Profile.mass_add, Box.bar_add_compl, Box.mass_profile]

private theorem bar_mass (A : Box r) :
    (A.bar hs).mass ≤ A.mass :=
  (le_add_of_nonneg_right (A.bar hs.compl).mass_nonneg).trans_eq (pair_mass hs A)

include hb ha in
private theorem ac_mass : A.mass ≤ C.mass := by
  rw [Box.mass, Box.mass, hb]
  exact mul_le_mul_of_nonneg_right ha C.band.len_pos.le

end

omit [SecondCountableTopology T.K] [HavePin] in
private theorem period : HasPeriod (stab L.K (x)) (logPrime p) := by
  rw [← per_eq (L := L) p e]
  exact (x).hasPeriod_stab

include hi hb hd hv ha hw in
private theorem one_sided :
    (P).sp ((x).residue (hl.kernel w (C.bar hs))) ≤
      (P).sp (hl.kernel w (A.bar hs)) := by
  have hC := (bar_mass hs C).trans hw
  have hA := ((bar_mass hs A).trans (ac_mass hb ha)).trans hw
  obtain ⟨b,hb'⟩ := (C.bar hs).fiber_bdd (x)
  have bnd y := (le_abs_self _).trans (hb' y)
  have date := (x).endDate hC
  rw [label_compactPt] at date
  rw [(hl.arcLaws (some p)).kernel hC (label_compactPt ..)]
  refine (hl.pinLaws date bnd).eval e hA hd ?_
  have lp : 0 < logPrime p := A.band.len_pos.trans (short_band hl p A)
  have safe : Contact.SpanSafe (Place.ratEquiv.symm (x).label).period
      A.band.len 1 (logPrime p) := by
    rw [per_eq]
    exact Contact.spanSafe_discrete lp (short_band hl p A)
  refine Pressure.of_spanSafe (u := A.band.lo) date.measurable date.nonneg bnd safe hd ?_
  intro z hz
  obtain ⟨ht,hk⟩ := (A.bar_pos_iff hs).mp hz
  have ct : z.1.toAdd ∈ C.band.region := hb ▸ ht
  refine ⟨⟨ht.1.le, ?_⟩, ?_⟩
  · rw [FBand.len, add_sub_cancel]
    exact ht.2
  have le : A.band.lower ≤ scale z := Real.exp_le_exp.mpr ht.1.le
  rw [C.fiber_bar hs (period p e) (short_band hl p C).le hi ct,
    Box.bar_mem C hs ⟨ct,hk⟩, Box.bar_mem A hs ⟨ht,hk⟩, one_mul,
    ← le_sub_iff_add_le', div_le_iff₀ (scale_pos _)]
  rw [← mul_sub, mul_comm (logPrime p)]
  exact hv.trans (mul_le_mul_of_nonneg_left le (mul_nonneg (sub_nonneg.mpr ha) lp.le))

include hi hw in
private theorem pin_split :
    (x).residue (hl.kernel w (C.bar hs)) ⊔
      (x).residue (hl.kernel w (C.bar hs.compl)) = ⊤ := by
  apply L.D.sub.incl.injective
  rw [L.D.sub.incl.app_sup, ← tanKernel_eq_residue, ← tanKernel_eq_residue,
    L.D.sub.incl.app_top]
  refine hl.contactLaws.split _ ((pair_mass hs C).le.trans hw) ?_
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z,hz,rfl⟩ ⟨a,ha,he⟩
  have pos (s : Set L.K) (h : MeasurableSet s) {z}
      (hi : ∀ g : L.Z, g • (x) = (x) → g.1 = 1 → ∀ k, k ∈ s ↔ k * g.2 ∈ s)
      (hz : (C.bar h) z ≠ 0) :
      0 < (C.bar h).fiber (x) (z • (x)) := by
    have hp := lt_of_le_of_ne ((C.bar h).nonneg z) (Ne.symm hz)
    rw [C.fiber_bar h (period p e) (short_band hl p C).le hi ((C.bar_pos_iff h).mp hp).1]
    exact mul_pos (C.band.len_pos.trans (short_band hl p C)) hp
  have pa := pos _ hs.compl (fun g hg h1 k => not_congr (hi g hg h1 k)) ha
  rw [show a • (x) = z • (x) from CompactPt.ext he] at pa
  exact (lt_min (pos _ hs hi hz) pa).ne'
    (congrFun (C.fiber_bar_min hs (period p e) (short_band hl p C).le hi) _)

private theorem codim (f : Profile L.K) (hf : f.mass ≤ w) :
    L.unary.mass (hl.wire w) - rk (hl.kernel w f) = t.mult * f.mass := by
  rw [← L.D.sub.incl.rk_app (hl.kernel w f), hl.onWires.incl_kernel]
  rw [← WinRead.rank_map_wire (F := B.R.nInclT) L.D.sub.incl]
  exact (hl.rankedPackets.codim w w.coe_nonneg f).trans (by rw [min_eq_right hf])

private theorem profile_le :
    hl.kernel w A.profile ≤ hl.kernel w (A.bar hs) := by
  apply L.D.sub.incl.app_le_app.mp
  rw [hl.onWires.incl_kernel, hl.onWires.incl_kernel]
  exact hl.rankedPackets.anti w w.coe_nonneg (A.bar_le_profile hs)

include hi hb ha hd hv hw in
private theorem mask_aux :
    (P).sp (hl.kernel w (A.bar hs)) =
      (P).sp (hl.kernel w A.profile) ⊔
      (P).sp ((x).residue (hl.kernel w (C.bar hs))) := by
  have hu := one_sided hl p e hs hi hb ha hd hv hw
  have hv' := one_sided hl p e hs.compl
    (fun g hg h1 k => not_congr (hi g hg h1 k)) hb ha hd hv hw
  have tng := (HaveCompactRead.lawsRead L).evalRead_tangent (some p) e
  have g := tng.good d
  refine split_eq hu hv' ?_ (g.obs.mono (profile_le hl hs)) (g.obs.mono (profile_le hl hs.compl)) ?_
  · rw [← (tng.lights d).sp_sup (tng.mem _) (tng.mem _),
      pin_split hl p e hs hi hw, g.sp_top]
  · rw [g.rk_top, g.rk_sp, g.rk_sp, g.rk_sp, ← mul_add, ← mul_add]
    congr 1
    have hA := (ac_mass hb ha).trans hw
    have z := hl.codim (A.profile) ((A.mass_profile).le.trans hA)
    have z₁ := hl.codim _ ((bar_mass hs A).trans hA)
    have z₂ := hl.codim _ ((bar_mass hs.compl A).trans hA)
    rw [Box.mass_profile, ← pair_mass hs A, mul_add] at z
    linarith only [z,z₁,z₂]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Tower.Level.IsTape
open scoped Ac

private theorem ker_seq_graph {C : Ac} (S : PP C) {X Y Z : C} (f : Mor X Y)
    (R : S.pred (bip Y Z)) :
    S.ker (S.seq (S.graph f) R) = S.pre f (S.ker R) := by
  simp [pp_chase]

public theorem HaveMask.make [HavePin] [HaveLevelContact] [HaveTight] : HaveMask where
  pre_kernel {_} _ _ {_} _ _ {L} {_ _ _} hl {q} hq {v} hv e d {w u} h {f} hf := by
    have p := hl.tightLaws.eval hq hv e d
    let S := (L.evalRead v e d).toRankPP.toPP
    have ker {w} (hw : f.mass ≤ (w : NNReal)) :
        S.ker ((L.evalRead v e d).sp (hl.proj q w f)) =
          (L.evalRead v e d).sp (hl.kernel w f) := by
      rw [p.proj_def hw, RawPP.ker, ← PP.pre_seq, bip.inl_desc, PP.pre_aid]
    rw [← ker (hf.trans h), ← ker hf, ← p.proj_travel hf h]
    exact (ker_seq_graph S _ _).symm
  mask hl p e _ hs hi _ _ hb ha _ hd hv _ hw := mask_aux hl p e hs hi hb ha hd hv hw

end OAI.NumberTheory.Langlands.FundamentalCurve
