module

public import OAI.NumberTheory.RankCircuits.Freeze.Lobe
public import OAI.NumberTheory.RankCircuits.Freeze.Tangent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false

theorem Gilt.exchange {r : Row} {c : ℕˢ} {η : ℝˢ} (n : Gilt z.E r c η)
    (v : Pole) (T : Pick z.E) {P : ℝ} (p : 0 < P) (F : z.Z.Pt) :
    topS.ofReal P * z.rowQuery r v T (η * std P) F = z.rowQuery r v T η F := by
  have k : 0 < std P := by standardize; assumption
  have f := n.fine
  unfold Archive.rowQuery
  have i := n.liter
  rw [z.peep_literal _ _ (by trop),z.peep_literal _ _ (by trop)]
  rw [z.ping_fee _ (by trop) (by trop),z.ping_fee _ (by trop) (by trop),← mul_assoc]
  congr 1
  xrtrop

namespace Cruise.Presto

variable {R : Cruise z} (h : R.Presto)
  {v : Pole} {x : Port z.E → ℝ} {side : Bool} {c : ℕˢ} {η : ℝˢ} {T : Pick z.E}
  (tr : R.Rings v x) (n : Gilt z.E (R.lane side) c η) (j : Priced T)

include h tr n j

theorem slope (hx : x ≠ 0) :
    Mine.TangentSlope (fun p => R.ear side (std p)) x
      (z.rowQuery (R.lane side) (pound c v) T η) := by
  intro p F l
  rw [← n.exchange _ _ (p.price_pos hx)]
  refine (h.unit_slope tr n.toGlint j hx p F l).mul_left_nonneg ?_ (by trop)
  have b := p.price_nonneg x; shadow_part topS.R at b; exact b

theorem below : BelowPrice (fun p => R.ear side (std p)) x
    (z.rowQuery (R.lane side) (pound c v) T η) := by
  intro p
  have b := h.price tr n.toGlint j (ns_std p)
  rw [HPanel.price_std,Scale.res_std] at b
  exact b.le

theorem calibrated (hx : x ≠ 0) :
    HCalibrated (R.ear side) (std x)
      (z.rowQuery (R.lane side) (pound c v) T η) :=
  (Mine.calibrated_of_slope (h.mirror side).mirror hx (h.below tr n j)
     (h.slope tr n j hx)).extend (h.mirror side) hx (fun _ b => (h.price tr n.toGlint j b).le)

theorem burst (hx : x ≠ 0) (p) :
    Mine.Burst (R.ear side (std p)) (p.price x)
      (z.rowQuery (R.lane side) (pound c v) T η) :=
  Mine.burst_of_slope (h.mirror side).mirror hx (h.below tr n j)
    (h.slope tr n j hx) p

end Cruise.Presto

structure Snap {g} {A : Arena g} {V : A.Obj} [A.BoxCompact]
    (J : Loss V) (X Y : V.Pt) : Prop where
  burst : 5/2 ≤ₐ[2] J.envelope.D X
  finite : J.envelope.D X ≼ 1
  almost : Almost W J X Y

theorem Gilt.times {r : Row} {c : ℕˢ} {η : ℝˢ} (n : Gilt z.E r c η)
    (v : Pole) (T : Pick z.E) {P : ℝ} (p : 0 < P) :
    topS.ofReal (Real.exp 3 / P) • z.rowQuery r v T η =
    topS.res pulseTime • z.rowQuery r v T (η * std P) := by
  ext F
  rw [Loss.smul_apply,Loss.smul_apply,← n.exchange _ _ p,← mul_assoc,pulseTime_std,Scale.res_std]
  congr 1
  have k := Real.exp_pos 3
  shadow_part topS.R at p
  shadow_part topS.R at k
  rw [cast_div,max_eq_left (by positivity),max_eq_left k.le,div_mul_cancel₀ _ p.ne']

namespace Cruise.Presto

variable {R : Cruise z} (h : R.Presto)
  {v : Pole} {q : ℝ} (p : 0 < q) {c : ℕˢ} {η : ℝˢ} {T : Pick z.E}
  (tr : R.Rings v (Pi.single (stern z.E) q)) (n : Gilt z.E (R.lane false) c η) (j : Priced T)

include h

theorem near_center : (R.bow 0).d (R.pair 0) ≺ 1 := by
  have c : HPanel.c (0 : Pano z) = std 1 := by standardize; rfl
  have b := h.near (p:=0) (m:=1) ⟨ns_std _,by rw [c]; exact aboard_one⟩
  simpa [z.motion_one] using b

include p tr n j

theorem snap :
    Snap (topS.ofReal (Real.exp 3 / q^2) • z.rowQuery (R.lane false) (pound c v) T η)
      (R.pair 0) R.pop := by
  let J := topS.ofReal (Real.exp 3 / q^2) • z.rowQuery (R.lane false) (pound c v) T η
  have e : (0 : Panel (Port z.E)).price (Pi.single (stern z.E) q) = q^2 := by
    change Real.exp 0 * (1 : SPD (Port z.E)).eval _ = _; simp [sq]
  have u := Mine.envelope_price (h.below tr n j)
    (show 0 ≤ Real.exp 3 / q^2 by positivity) 0
  change J.envelope.D (R.bow 0) ≤ₐ[2] _ at u
  have w : J.envelope.D (R.bow 0) ≼ 1 := by trop only [u]
  have k := Mine.D_close J.envelope h.near_center w
  change Snap J _ _
  refine ⟨AlmostLE.trans ?_ k.le,by trop only [k,w],?_⟩
  · have b := h.burst tr n j (by simp [p.ne']) 0
    rw [e] at b; exact b
  have s := h.hears false (p:=0) (ns_std _)
  rw [show HPanel.b (0 : Pano z) = 0 by standardize; rfl] at s
  unfold J pop Instrument.probeAfter
  rw [n.times _ _ (by positivity),clocks0_b,show R.t = R.t+0 by ring]
  apply s.pulse j
  have f : hsingle (std (stern z.E)) 1 =
      fx 0 (q^2) • stdLight z.E (Pi.single (stern z.E) q) := by
    unfold fx
    standardize
    ext i; by_cases hi : i = stern z.E <;>
      simp [hi, Real.sqrt_sq p.le,p.ne']
  rw [← flash_lash z.E s.ok,f,flash_smul]
  exact n.points tr (ns_std _) (by rw [flash_norm]; exact stdLight_bound ..) (by positivity)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Presto
