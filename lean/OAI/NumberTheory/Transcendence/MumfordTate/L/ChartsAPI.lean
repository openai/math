module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Charts
public import OAI.NumberTheory.Transcendence.Deep.Gauss.AlgRel

import OAI.NumberTheory.Transcendence.MumfordTate.L.CuspDisk
import OAI.NumberTheory.Transcendence.MumfordTate.L.Stage
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
import OAI.NumberTheory.Transcendence.Shared.MatrixBlocks

/-!
# Sheet chart API

A valid sheet chart gives a stage whose loop matrices are permutations,
regardless of the number of sheets. Its physical changes satisfy the
regularity requirements. Cusp sums work on the whole specified punctured
disk, also for station program entries.

We include a generic lemma for transferring relations through stations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Curves Matrix Path.Homotopic.Quotient
open scoped Kronecker Matrix.Norms.Operator

local notation "cl" => Path.Homotopic.Quotient.mk

section
variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] (a c : GL I R) (b d : GL J R)

lemma mkron_mul : a.kronecker b * c.kronecker d = (a*c).kronecker (b*d) :=
  Units.ext (mul_kronecker_mul ..).symm

lemma mkron_inv : (a.kronecker b)⁻¹ = a⁻¹.kronecker b⁻¹ := rfl

end

/-! ## Relation transfer -/

namespace Station

variable {R K L T F Sh ι : Type} [CommRing R] [CommRing K] [CommRing L]
  [Algebra R K] [Algebra R L]

/-- Entrywise relation. -/
structure Related (D : AlgRel R K L)
    (s : Station T F Sh ι K) (t : Station T F Sh ι L) : Prop where
  rd (i) : D.rel (s.rd i) (t.rd i)
  wd (i) : D.rel (s.wd i) (t.wd i)
  lbl (r) : D.rel (s.lbl r) (t.lbl r)
  proj (r i j) : D.rel (s.D r i j) (t.D r i j)

variable {D : AlgRel R K L} {s : Station T F Sh ι K} {t : Station T F Sh ι L}

lemma Related.mat [Fintype T] [Fintype F] [Fintype ι]
    (h : Related D s t) {z : T → K} {w : T → L} (hz : ∀ i, D.rel (z i) (w i))
    (op : Op T F) {a : K} {b : L} (ha : D.rel a b) (d e : ℕ) (i j) :
    D.rel (s.mat z op a d e i j) (t.mat w op b d e i j) := by
  let u : Station T F Sh ι D.graph :=
    ⟨fun i => ⟨(s.rd i, t.rd i), h.rd i⟩,
     fun i => ⟨(s.wd i, t.wd i), h.wd i⟩,
     fun i => ⟨(s.lbl i, t.lbl i), h.lbl i⟩,
     fun r => of fun i j => ⟨(s.D r i j, t.D r i j), h.proj r i j⟩⟩
  let v : T → D.graph := fun i => ⟨(z i, w i), hz i⟩
  let c : D.graph := ⟨(a,b), ha⟩
  let f := (RingHom.fst K L).comp D.graph.val.toRingHom
  let g := (RingHom.snd K L).comp D.graph.val.toRingHom
  change D.rel ((u.map f).mat (f ∘ v) op (f c) d e i j)
    ((u.map g).mat (g ∘ v) op (g c) d e i j)
  rw [← Station.map_mat, ← Station.map_mat]
  exact (u.mat v op c d e i j).property

lemma Related.steps [Fintype T] [Fintype F] [Fintype ι]
    (h : Related D s t) {z : T → K} {w : T → L} (hz : ∀ i, D.rel (z i) (w i))
    (sc : Script T F) {a : ℕ → K} {b : ℕ → L} (d i : ℕ) (ha : D.rel (a i) (b i)) (j k) :
    D.rel (s.steps z sc a d i j k) (t.steps w sc b d i j k) :=
  h.mat hz (sc.op i) ha (width d i) (width d (i+1))
    (j.1.1,j.1.2,j.2) (k.1.1,k.1.2,k.2)

end Station

/-! ## Sheet stage -/

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

lemma Core.Mn_top (C : Core T F) {n : ℕ} (p : C.Loop) (v : F ⊕ T → ZMod n) :
    ((C.Mn n p).val *ᵥ v) ∘ Sum.inr = v ∘ Sum.inr := by
  change (((C.M p).val.map (algebraMap ℤ (ZMod n))) *ᵥ v) ∘ Sum.inr = _
  simp [mulVec_comp_inr, toBlocks₂₁_map, toBlocks₂₂_map, C.M₂₁, C.M₂₂]

namespace Charts

variable {C : Core T F} {n : ℕ} {Sh : Type} [Fintype Sh] [DecidableEq Sh]
  {x : C.plane} {X : Charts C n Sh}

/-- Stage for just the sheet factor. -/
def stage (X : Charts C n Sh) : Stage C.toBase Sh where
  chart p := (X.chart p)⁻¹
  mon p := X.chart (.refl _) * (X.chart p)⁻¹

namespace Valid

lemma perm (h : X.Valid) (p : C.Loop) :
    (X.stage.mon p)⁻¹.val = (1 : Matrix Sh Sh ℂ).submatrix (X.move p) id := by
  have hcp : (X.chart p).val =
      (X.chart (.refl _)).val.submatrix (X.move p) id := by
    ext i j
    simpa using h.trans p (.refl _) i j
  change (X.chart (.refl _) * (X.chart p)⁻¹)⁻¹.val = _
  rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, hcp]
  rw [← Units.mul_inv (X.chart (.refl _))]
  rfl

lemma perm_apply (h : X.Valid) (p : C.Loop) (i j) :
    (X.stage.mon p)⁻¹.val i j = if X.move p i = j then 1 else 0 := by
  rw [h.perm]
  exact one_apply ..

lemma chart_trans (h : X.Valid) (p : C.Loop) (q : πpath C.anchor x) :
    X.chart (p.trans q) = (X.stage.mon p)⁻¹ * X.chart q := by
  apply Units.ext
  ext i j
  simp only [h.trans, Units.val_mul, mul_apply, h.perm_apply]
  simp

lemma stage_valid (h : X.Valid) : X.stage.Valid where
  trans p _ q := by
    change (X.chart (p.trans q))⁻¹ = _
    rw [h.chart_trans, _root_.mul_inv_rev, inv_inv]
    rfl
  analytic p i j := (analyticAt_op_iff.mpr (h.analytic p)).op_unit_inv.op_apply i j

lemma move_trans (h : X.Valid) (p q : C.Loop) :
    X.move (p.trans q) = X.move q * X.move p := by
  ext i
  have hm := congrArg (fun g => g⁻¹.val i (X.move q (X.move p i)))
    (h.stage_valid.mon_trans p q)
  simp only [_root_.mul_inv_rev, Units.val_mul, mul_apply, h.perm_apply] at hm
  simpa using hm

lemma move_refl (h : X.Valid) : X.move (.refl _) = 1 := by
  simpa using h.move_trans (.refl _) (.refl _)

lemma move_symm (h : X.Valid) (p : C.Loop) :
    X.move p.symm = (X.move p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.move_trans]
  simp [h.move_refl]

lemma mon_apply (h : X.Valid) (p : C.Loop) (i j) :
    (X.stage.mon p).val i j = if i = X.move p j then 1 else 0 := by
  simpa only [h.stage_valid.mon_symm, inv_inv, h.move_symm, Equiv.Perm.inv_eq_iff_eq]
    using h.perm_apply p.symm i j

lemma top_move (h : X.Valid) (p : C.Loop) (s : Sh) :
    X.top (X.move p s) = X.top s := by
  rw [top, h.mon, C.Mn_top]
  rfl

lemma mon_bound (h : X.Valid) (p : C.Loop) : BothLE 1 (X.stage.mon p) := by
  have hp (q) : ‖(X.stage.mon q)⁻¹.val‖ ≤ 1 := by
    rw [h.perm]
    exact (opNorm_submatrix_le _ _ Function.injective_id).trans opNorm_one_le
  exact ⟨by simpa only [h.stage_valid.mon_symm, inv_inv] using hp p.symm, hp p⟩

lemma chart_ratio (h : X.Valid) (p q : πpath C.anchor x) :
    BothLE 1 (X.chart p * (X.chart q)⁻¹) := by
  have hm : X.chart p * (X.chart q)⁻¹ = X.stage.mon (q.trans p.symm) := by
    simpa only [stage, inv_inv] using h.stage_valid.chart_ratio q p
  exact hm.symm ▸ h.mon_bound _

lemma meter_moderate (h : X.Valid) {d : ℕ} (ht : X.Tame d) :
    Moderate X.meter d :=
  ⟨ht, fun _ => X.chart, fun _ p => h.chart_ratio p _, fun _ p => h.analytic p⟩

lemma meter_around (h : X.Valid) {R : ℝ} (hg : JetGeometry C.toBase R) :
    Around X.meter R := by
  have he : X.stage.directChart = X.meter⁻¹ := rfl
  simpa only [he, inv_inv] using h.stage_valid.around_inv hg

lemma phys_around (h : X.Valid) {R : ℝ} (hg : JetGeometry C.toBase R) (k i : ℕ) :
    Around (X.phys k i) R :=
  (h.meter_around hg).kronecker .one

lemma phys_moderate (h : X.Valid) {d : ℕ} (ht : X.Tame d) (k i : ℕ) :
    Moderate (X.phys k i) d := by
  obtain ⟨c, hc⟩ := ht
  unfold phys
  refine ⟨⟨c, fun x => ?_⟩, (fun _ p => (X.chart p).kronecker 1), ?_, ?_⟩
  · exact ((hc x).kronecker .one).mono (mul_one _).le
  · intro x p
    rw [mkron_inv, mkron_mul, inv_one, mul_one]
    exact ((h.chart_ratio p _).kronecker .one).mono (mul_one _).le
  · intro x p i j
    exact (h.analytic p i.1 j.1).mul analyticAt_const

/-! ## Cusp evaluation -/

lemma analytic_along (h : X.Valid) (r : ZMod n) (p : πpath C.anchor x) (i j) :
    AnalyticAt ℂ (fun z => X.along (p.trans (direct x (toU _ z))) r i j) (x : ℂ) := by
  have ha := analyticAt_op_iff.mpr (h.analytic p)
  exact ((ha.op_unit_inv.op_mul analyticAt_const).op_mul ha).op_apply i j

lemma cusp_all (h : X.Valid) (r : ZMod n) (p : Path C.anchor x) (hp : C.InCusp p) (i j) :
    HasSum (fun k => PowerSeries.coeff k (X.D r i j) * (x:ℂ)^k) (X.along (cl p) r i j) := by
  obtain ⟨δ, hd, hc⟩ := h.cusp r
  exact Base.cusp_hasSum (fun p => X.along p r i j)
    (fun p => h.analytic_along r p i j)
    _ hd (fun x hx p hp => hc x hx p hp i j) p hp

end Valid

variable [NeZero n]

/-- Station along a path. -/
def here (X : Charts C n Sh) (q : ℕ) (p : πpath C.anchor x) :
    Station T F Sh (ZMod n) ℂ where
  rd := (fun i => (C.R i : ℂ)) ᵥ* (C.A p)⁻¹.val
  wd := (C.A p).val.toBlocks₁₁ *ᵥ C.W
  lbl r := pick q (QZ.ofZMod n r)
  D := X.along p

open scoped LaurentSeries
open LaurentSeries

/-- Relation between a convergent power series and its value. -/
def seriesEval {z : ℂ} (hz : z ≠ 0) : AlgRel ℂ (PowerSeries ℂ) ℂ where
  rel s w := HasSum (fun n => PowerSeries.coeff n s * z ^ n) w
  add := by
    intro _ _ _ _
    simp only [← hasSumAt_coe]
    rw [map_add]
    exact HasSumAt.add
  mul := by
    intro _ _ _ _
    simp only [← hasSumAt_coe, map_mul]
    exact fun h g => h.mul g hz
  algebraMap r := by
    rw [← hasSumAt_coe, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    exact HasSumAt.C r

namespace Valid

lemma cusp_here (h : X.Valid) (q : ℕ) (p : Path C.anchor x) (hp : C.InCusp p) :
    Station.Related (seriesEval (C.ne_zero x)) (X.stat q) (X.here q (cl p)) := by
  obtain ⟨hr, hw⟩ := C.matches_cusp_all p hp
  refine ⟨fun i => ?_, fun i => ?_, fun r => ?_, fun r => h.cusp_all r p hp⟩
  · simpa [seriesEval, stat, Core.station, here] using hr i
  · simpa [seriesEval, stat, Core.station, here] using hw i
  · exact (seriesEval (C.ne_zero x)).algebraMap _

lemma cusp_program (h : X.Valid) (q : ℕ) (p : Path C.anchor x) (hp : C.InCusp p)
    (z : T → ℂ) (sc : Script T F) (a : ℕ → ℂ) (d i : ℕ) (j k) :
    HasSum (fun m =>
        PowerSeries.coeff m ((X.stat q).program z sc a d i j k) * (x:ℂ)^m)
      ((X.here q (cl p)).steps z sc a d i j k) :=
  (h.cusp_here q p hp).steps (fun l => (seriesEval (C.ne_zero x)).algebraMap (z l)) sc d i
    (a := PowerSeries.C ∘ a) (b := a) ((seriesEval (C.ne_zero x)).algebraMap (a i)) j k

end Valid
end Charts
end OAI.NumberTheory.Transcendence.MumfordTate.L
