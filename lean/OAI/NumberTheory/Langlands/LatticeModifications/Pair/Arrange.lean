module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Ranges
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridClosure
public import OAI.NumberTheory.Langlands.Price.InitialAPI

import OAI.NumberTheory.Langlands.BenchNear
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-! # Coverage of positive price ranges -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Probe Panel Plate

namespace Range

variable [MeshAPI] (d : ℕ)

abbrev C := Layout.c (one d)
abbrev fee := (table (one d)).height drift
def K : ℝ := 2*C d + fee d + d + 1
omit [MeshAPI] in lemma cp : 0 < C d := Layout.c_pos _
lemma fp : 0 < fee d := (table _).height_pos _
lemma kp : 0 < K d := by unfold K; linarith [cp d, fp d]

variable {d} (r : Range (K d))

lemma step : (r.s : ℝ) ≤ r.H :=
  (le_mul_of_one_le_left (Rat.cast_nonneg.mpr r.pos.le)
    (by unfold K; linarith [cp d, fp d])).trans r.mesh

lemma boxes : r.Boxes d := by
  have cut : d * (r.s : ℝ) < K d * r.H :=
    (mul_le_mul_of_nonneg_left r.step (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right (by unfold K; linarith [cp d, fp d]) r.high)
  have left := cut.trans_le r.left
  have right := cut.trans_le r.right
  have le : (d : ℝ) ≤ r.n :=
    le_of_mul_le_mul_right (by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
        (Rat.cast_nonneg.mpr r.pos.le)]) (Rat.cast_pos.mpr r.pos)
  exact ⟨by exact_mod_cast le, by linarith, by linarith⟩

/-- Re-price for a rational pencil with expansion coefficient `L`, at
center `a+L`, height `h`. -/
lemma format [BoxedAPI] [ComparisonAPI] {L h : ℚ}
    (lo : r.c - r.a ≤ L) (hi : (L : ℝ) ≤ r.c - r.a + r.H)
    (down : r.H ≤ h) (up : (h : ℝ) ≤ 2*r.H) :
    ∃ p : Plate d 0, p.top = r.n ∧ p.step = r.s / L ∧ p.Ready (h/L) := by
  have lp := ((mul_pos (kp d) r.high).trans_le r.left).trans_le lo
  have lh : 0 < h / L :=
    div_pos (Rat.cast_pos.mp (r.high.trans_le down)) (Rat.cast_pos.mp lp)
  let g : Plate.Layout (one d) :=
    ⟨r.s / L, div_pos r.pos (Rat.cast_pos.mp lp), r.n, fun _ => r.boxes.le⟩
  suffices plans : g.Plans (h/L) by
    obtain ⟨b,ok⟩ := plans 0
    exact ⟨⟨g.step,g.pos,g.top,g.fits (),b⟩,rfl,rfl,ready_of_planned _ ok⟩

  -- Room to spare in front of both boxes.
  have room : (h : ℝ)*C d + d*r.s ≤ K d * r.H - r.H := by
    unfold K
    linarith only [mul_le_mul_of_nonneg_right up (cp d).le,
      mul_le_mul_of_nonneg_left r.step (Nat.cast_nonneg d),
      mul_pos (fp d) r.high]
  have fee : fee d * (r.s : ℝ) ≤ h :=
    ((mul_le_mul_of_nonneg_right (by unfold K; linarith [cp d])
      (Rat.cast_nonneg.mpr r.pos.le)).trans r.mesh).trans down

  refine g.get lh ?_ ?_ ?_
  · rw [show dim (one d) = d by simp [dim,one]]
    dsimp only [g]
    rw [Rat.cast_div, Rat.cast_div, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div]
    apply (div_le_iff₀ lp).mpr
    change _ * C d + _ ≤ _
    linarith only [room, r.high, r.left, lo]
  · rw [show dim (one d) = d by simp [dim,one]]
    dsimp only [g]
    rw [Rat.cast_div, Rat.cast_div, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
      ← mul_div_assoc, div_sub_one lp.ne']
    apply div_le_div_of_nonneg_right _ lp.le
    change _ * C d + _ ≤ _
    linarith only [room, hi, r.right]
  · dsimp only [g]
    rw [Rat.cast_div,Rat.cast_div, le_div_iff₀' (fp d), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right fee lp.le

end Range

open Illum Supply PIT Lab

section

variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
      {f : Starlight} {F : Face} {m : f.records I}
      {O : Objective (f.years I) U F m} {d : ℕ} (rt : Routes O d)

include rt in
def label : (Qty × O.D) →+ (O.ι → ℝ) :=
  AddMonoidHom.mk' (fun x => qr (O.head.label x.1 x.2)) (by
    intro x y
    dsimp only [Prod.fst_add,Prod.snd_add]
    rw [rt.head.label_add, map_add])

include rt

lemma scale (x) (y) (a : ℚ) :
    qr (O.head.label (a • x) (a • y)) =
      (a : ℝ) • qr (O.head.label x y) := by
  change label rt (a • (x,y)) = _ • label rt (x,y)
  rw [map_rat_smul, Rat.cast_smul_eq_qsmul]

lemma threshold {σ : O.Scope} (h : σ.Open) {S : Set (O.ι → ℝ)}
    (cpt : IsCompact S) (pos : ∀ l ∈ S, O.L.Pos l) :
    ∃ T : ℝ, ∀ (v : Qty) (b : O.D), F.supports v → qr (O.head.label v b) ∈ S →
      ∀ a : ℚ, T < (a : ℝ) → σ.Allows (a • v) (a • b) := by
  obtain ⟨x,y,p⟩ := h.some
  obtain ⟨t,_,f⟩ :=
    compact_fits (isCompact_singleton (x := label rt (x,y))) cpt pos
  refine ⟨t,fun v b sub mem a ha => ?_⟩
  have live : O.head.live (a • v - x) (a • b - y) := by
    apply rt.head.live_of_pos
    · intro j hj
      simp [sub j hj,(rt.head.bright p.live).1.supports j hj]
    · change O.L.Pos (label rt (a • (v,b) - (x,y)))
      have le := (f _ (Set.mem_singleton _) _ mem).le.nn_sub
      have gap := (pos _ mem).smul (sub_pos.mpr ha)
      rw [map_sub,map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
      have := gap.add_nn le
      rw [sub_smul, ← add_sub_assoc, sub_add_cancel] at this
      exact this
  exact ⟨by simpa using rt.head.live_add p.live live, by simpa using h.add p live⟩

lemma pricing (a : ℚ) (v b) {L h : ℚ} (lp : 0 < L)
    (t : Track O d (a • v) (a • b) (L • v) (L • b)) :
    re (t.price (h/L)) = (-(a : ℝ)-L) • qr (O.head.label v b) ∧
    im (t.price (h/L)) = (h : ℝ) • qr (O.head.label v b) := by
  have real : re (pt (z (h/L))) = -Euler.axis () := by
    funext u
    simp [Euler.axis_eq_single]
  have imag : im (pt (z (h/L))) = ((h : ℝ)/L) • Euler.axis () := by
    funext u
    simp [Euler.axis_eq_single]
  unfold Beamlet.price
  constructor
  · rw [t.s.route.re_run,real]
    simp [t.dir,t.origin,scale rt,sub_eq_add_neg,add_smul]
  · rw [t.s.im_route,imag,map_smul,rx_axis,t.s.mat_axis,t.dir,scale rt,
      smul_smul,div_mul_cancel₀ _ (Rat.cast_pos.mpr lp).ne']

end

namespace Range

variable [Price.InitialAPI] {ι : Type} {L : Lab ι} {k : ℕ} {K : ℝ}
    (r : Range K)

lemma near {C : TriCat} {P : L.Chart C} (bench : P.Bench k)
    {w : ι → ℚ} (pos : L.Pos (qr w)) {z' : ι → ℂ}
    {e l h : ℝ}
    (real : re z' = (-(r.a : ℝ)-l) • qr w)
    (imag : im z' = h • qr w)
    (ep : 0 < e) (em : e ≤ 1/2) (tiny : 8*k*e ≤ 1/1000)
    (lo : r.c - r.a ≤ l) (hi : l ≤ r.c - r.a + e*r.H)
    (down : r.H ≤ h) (up : h ≤ r.H + e*r.H) :
    r.z w ∈ L.tube ∧ z' ∈ L.tube ∧ (P.price z').Close (P.price (r.z w)) (1/1000) := by
  have hz : r.z w ∈ L.tube := by simpa [mem_tube,z] using pos.smul r.high
  refine ⟨hz, by rw [mem_tube,imag]; exact pos.smul (r.high.trans_le down), ?_⟩
  apply Price.Close.symm
  refine (bench.close hz ep em ?_).mono tiny
  simp only [FitsC, map_sub, real, imag, z, map_add, re_rc, re_ic,
    im_rc, im_ic, add_zero, zero_add, smul_smul, ← sub_smul]
  exact ⟨pos.nn.fits.smul_abs (abs_le.mpr (by constructor <;> linarith)),
    pos.nn.fits.smul_abs (abs_le.mpr (by constructor <;> linarith))⟩

end Range

namespace Range

variable [Price.InitialAPI] [MeshAPI] [BoxedAPI] [ComparisonAPI]

lemma organize (d k : ℕ) (r : Range (K d)) :
    ∃ p : Plate d 0, r.Organizes k p := by
  obtain ⟨e,ep,em,tiny⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1/2 ∧ 8*k*e ≤ 1/1000 := by
    refine ⟨(1/1000)/(8*k+1), by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]; linarith
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have eH := mul_pos ep r.high
  have eH' : e*r.H ≤ r.H :=
    mul_le_of_le_one_left r.high.le (by linarith)
  obtain ⟨L,lo,hi⟩ := exists_rat_btwn (lt_add_of_pos_right (r.c - r.a) eH)
  obtain ⟨h,down,up⟩ := exists_rat_btwn (lt_add_of_pos_right r.H eH)
  have lp := Rat.cast_pos.mp (((mul_pos (kp d) r.high).trans_le r.left).trans lo)
  have hp := Rat.cast_pos.mp (r.high.trans down)
  obtain ⟨p,top,step,ready⟩ :=
    r.format lo.le (by linarith) down.le (by linarith)
  refine ⟨p,top,?_⟩
  intro I _ U f F m O σ v b rt hσ bench sub pos allows
  have live := rt.scale (rt.head.live_of_pos sub pos) L lp
  obtain ⟨t⟩ := rt.tracks (a := r.a • b) (rt.head.bright allows.live).1.supports live
  have price := pricing rt r.a v b lp (h := h) t
  obtain ⟨tube,up',close⟩ := r.near bench pos price.1 price.2 ep em tiny lo.le hi.le down.le up.le
  have scalar (x) : p.grade x * L = x.val () * r.s := by
    rw [p.grade_eq,step,mul_right_comm,div_mul_cancel₀ _ lp.ne',mul_comm]
  refine ⟨tube,t.toBeamlet,(t.safe rt hσ allows live).on p,
    ⟨_,div_pos hp lp,ready,up',close⟩, fun x => ?_, fun x => ?_⟩
  · rw [t.width,smul_smul,scalar,add_smul]
  · rw [t.yaw,smul_smul,scalar,add_smul]

end Range

public theorem ranges [Price.InitialAPI] [MeshAPI] [BoxedAPI] [ComparisonAPI] :
    Ranges where
  grids d := ⟨Range.K d, Range.kp d, fun _ r => ⟨r.boxes,r.organize ..⟩⟩
  threshold rt := threshold rt

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
