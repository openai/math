module

public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Insured
public import OAI.NumberTheory.Langlands.Octant
public import OAI.NumberTheory.Langlands.Prism.PrismMarginal
public import OAI.Geometry.Langlands.DilationRecognition
import OAI.NumberTheory.Langlands.Prism.PrismSeparating
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.PrismLamp
import OAI.NumberTheory.Langlands.Tits.TitsBT

/-!
# Room ingredients at a half-flat in a BT space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open Geometry.Langlands


open _root_.MeasureTheory Annuli Oct Oct.Axis

/-- A gallery for reading a half-flat, based at the given origin. -/
structure Gallery (X : Type) [Lattice X] [Ranked X] [BT X]
    [MetricSpace X] [Zero X] (g : Gram) (x : Oct → X) where
  plane : IsPlane g x
  L : Type
  [cl : CompleteLattice L]
  [rkL : Ranked L]
  [ok : CutOK L]
  Q : Prism L (0 : X)
  F : Oct → Score2 L
  flat : IsPlane g F
  sends a : Q.Sends (F a) (x a)
  G : Grid Glass L
  lights : Lights F G

namespace Gallery

attribute [instance] cl rkL ok

variable {X : Type} [Lattice X] [Ranked X] [BT X]
    [MetricSpace X] [Zero X] {g : Gram} {x : Oct → X}

section
variable [BTMetric X] [CompleteSpace X] [CAT0 X] [RecognitionAPI.{0}]


open _root_.Filter

/-- Lift the half-flat to the cone of rays; recognize on lamps. -/
theorem make (h : IsPlane g x) : Nonempty (Gallery X g x) := by
  let j (a : Oct) := titsEnd fun t => x (a.mul t)
  have ray (a) {t : ℝ} (ht : 0 ≤ t) : (j a).ray 0 t = x (a.mul t) := by
    have r : IsGeoRay (fun u => x (a.mul u)) := by
      intro u v hu hv
      dsimp only
      rw [Oct.mul_one, Oct.mul_zero, h.zero]
      refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
      rw [mul_pow, sq_abs, h.norm_sq, h.metric, Δ_two _ _ hu hv]
    simpa only [j, Oct.mul_zero, h.zero] using r.titsEnd_ray ht
  have endpt (a) : (j a).ray 0 1 = x a := by rw [ray _ zero_le_one, Oct.mul_one]
  have norm' (ξ : Tits X) : dist (ξ.ray 0 1) 0 = dist ξ 0 := by
    simpa using ξ.dist_ray 0 zero_le_one (le_refl 0)
  have zero : j 0 = 0 := by
    rw [← dist_eq_zero, ← norm', endpt, h.zero, dist_self]
  have sun : IsSolar 0 0 (fun ξ : Tits X => ξ.ray 0 1) := {
    norm ξ := by rw [← dist_eq_d₂, ← dist_eq_d₂]; exact norm' ξ
    map_shift ξ t := by rw [Tits.shift_ray _ _ _ zero_le_one, one_mul]
    monotone := fun _ _ l => Tits.ray_mono l _ _ }

  have flat : IsPlane g (fun a => scanLamp _ (j a)) := by
    refine ⟨by rw [zero, scanLamp_zero], fun a b => ?_⟩
    rw [dist_scanLamp]
    refine tendsto_nhds_unique (((j a).tendsto_ratio (j b) 0 0).pow 2)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_pow, ray a ht.le, ray b ht.le, h.metric, Δ_mul _ _ _ ht.le,
      mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')]
  obtain ⟨G,hg⟩ := flat.lights
  exact ⟨{
    plane := h
    L := Lamp (Tits X)
    Q := sun.prism
    F := _
    flat := flat
    sends a := by rw [← endpt a]; exact sun.prism_sends (j a)
    G := G
    lights := hg }⟩

end

variable (e : Gallery X g x)

lemma sends_mul (a : Oct) {t : ℝ} (ht : 0 ≤ t) :
    e.Q.Sends ((e.F a).toScore.scale t) (x (a.mul t)) := by
  have h := e.sends (a.mul t)
  rw [e.flat.mul_dilate _ ht, Score2.dilate_eq] at h
  exact h

lemma direct (i : Axis) :
    e.Q.Direct e.G i.coord (fun t => x (i.v.mul t)) :=
  ⟨_, e.lights i, fun _ h => e.sends_mul _ h.le⟩

private lemma opposite_mul {a b : Oct} (h : a+b = 0) (t : ℝ) :
    a.mul t + b.mul t = 0 := by
  have hp : a.p + b.p = 0 := congrArg Oct.p h
  have hr : a.r + b.r = 0 := congrArg Oct.r h
  have hy : a.y + b.y = 0 := congrArg Oct.y h
  ext
  · show (t ⊔ 0) * a.p + (t ⊔ 0) * b.p = 0
    rw [← mul_add, hp, MulZeroClass.mul_zero]
  · show (t ⊔ 0) * a.r + (t ⊔ 0) * b.r = 0
    rw [← mul_add, hr, MulZeroClass.mul_zero]
  · show (t ⊔ 0) * a.y + (t ⊔ 0) * b.y = 0
    rw [← mul_add, hy, MulZeroClass.mul_zero]

include e in
lemma midpoint [CAT0 X] {a b : Oct} (h : a+b = 0) :
    interp (x a) (x b) (1/2) = 0 := by
  have l := dist_interp_sq_le (x a) (x b) 0 (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  have p := e.plane.pair_add a b a
  have q := e.plane.pair_add a b b
  rw [pairing_comm (x b)] at p
  rw [h, e.plane.zero, zero_pairing, pairing_self, pairing] at p q
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact le_antisymm (l.trans (by linarith only [p,q])) (sq_nonneg _)


private lemma travels [CAT0 X] {i j : Axis} (h : i.v + j.v = 0)
    (c : j.coord = fun s => -i.coord s) :
    e.Q.Travels e.G i.coord := by
  intro t ht
  refine ⟨_, _, _, _, (e.lights i).scale ht.le, ?_, e.sends_mul _ ht.le,
    e.sends_mul j.v ht.le, e.midpoint (opposite_mul h _)⟩
  simpa only [c, mul_neg, neg_mul] using (e.lights j).scale ht.le

theorem carries [BTMetric X] [RankCC X] [CAT0 X] [BT.Flat X] :
    e.Q.Carries e.G := by
  refine Prism.carries_of_lines (fun b : Bool => (cond b P R).coord) ?_ ?_
  · rintro (_|_)
    exact e.travels rm rfl
    exact e.travels pm rfl
  · intro s t h
    exact (le_total s.y t.y).imp (fun l => ⟨h true, h false, l⟩)
      (fun l => ⟨(h true).symm, (h false).symm, l⟩)

lemma law_axis [RankCC X] (i : Axis) :
    MeasurePreserving i.coord e.G.law (displacement 0 (x i.v)) :=
  ⟨(e.lights i).meas, ((e.sends i.v).displacement.trans (e.lights i).law).symm⟩


end Gallery

namespace Gallery

variable {a : Arena} {g : Gram} {x x' : Oct → a.Y}
    (e : Gallery a.Y g x) (e' : Gallery a.Y g x') [BT.AptAPI.{0}]

abbrev room (w : PosReal) :=
  a.P.room a.origin (a.convolves.even _ e.Q) e.carries w

lemma beam (w : PosReal) (z : a.X) {t : ℝ} (ht : 0 ≤ t) :
    (e.room w).Reads (fun s => BTWin.clip 0 w (BT.shift z (t*s.y)))
      (BTWin.clip 0 w (a.P.mul z (x (Y.v.mul t)))) := by
  have m := (e.lights Y).scale ht
  have v := e.sends_mul Y.v ht
  exact a.P.reads_mul_room _ (fun q => a.convolves.even q _) v e.carries m
    (m.l1_iff.mp v.l2.l1) (v.rk_sub.trans m.mean) z w

lemma raw (w : PosReal) {S : Score a.B}
    (hs : ∀ t, 0 < t → a.Q.Sends (S.scale t) (x (R.v.mul t)))
    {f : ℝ → a.A} {z} (h : (a.I.reader S.grid).Reads f z) :
    (e.room w).Reads (fun s => a.H.rect w (f s.r)) (a.D.rect w z) :=
  (e.direct R).reads e.carries a.P _ _ _ hs (a.reads_single h w)


omit [BT.AptAPI] in
lemma mass : rk (⊤ : e.L) = 1 := e.Q.mass.symm.trans a.mass

omit [BT.AptAPI] in
lemma prob : IsProbabilityMeasure e.G.law :=
  ⟨by rw [← ofReal_measureReal, e.G.total, e.mass, ENNReal.ofReal_one]⟩

lemma common (hx : ∀ b : Oct, b.r = 0 → b.y = 0 → x b = x' b)
    (w : PosReal) (z : a.act w) {s} (hs : MeasurableSet s) :
    (e.room w).rect z (Glass.p ⁻¹' s) = (e'.room w).rect z (Glass.p ⁻¹' s) := by
  have k (i : Axis) (hr : i.v.r = 0) (hy : i.v.y = 0) :
      e'.Q.Direct e'.G i.coord (fun t => x (i.v.mul t)) := by
    have l (t) := hx (i.v.mul t) (by simp [mul, hr]) (by simp [mul, hy])
    simp_rw [l]
    exact e'.direct i
  exact e.carries.room_signed e'.carries (e.direct P) (k P rfl rfl)
    a.P _ _ _ (e.direct MP) (k MP rfl rfl) z hs

end Gallery

open ProbabilityTheory

theorem fruitLaw [BT.AptAPI.{0}] [RecognitionAPI.{0}] : FruitLaw where
  plate := by
    intro a K _ _ X _ _ I _ _ k p h T raw C η D hk hη _ B g π hf w
    choose rep hr using hf.onto
    let y (b) (z : Oct) := k.t.plate (rep b) z.p z.r z.y
    let x (b) (z : Oct) := k.put (y b z)
    have plane (b) : IsPlane k.t.gram (x b) := by
      constructor
      · exact (congrArg k.put (hk.ticket.origin (rep b))).trans hk.zero
      · intro z z'
        exact (congrArg (·^2) (hk.iso.dist_eq _ _)).trans
          (hk.ticket.metric (rep b) _ _ _ _ _ _ z.pos z'.pos)
    let e (b) := Classical.choice (Gallery.make (plane b))

    have law (b) (i : Axis) : MeasurePreserving i.coord (e b).G.law
        (gaussianReal 0 (Oct.norm k.t.gram i.v).toNNReal) := by
      have d := (e b).law_axis i
      have v := (plane b).norm_sq i.v
      unfold x at d v
      rw [← hk.zero, hk.iso.dist_eq] at v
      rw [hf.centered, v] at d
      exact d
    have leg (i) (z : Oct) :
        x (π i) z = k.put (k.t.plate i z.p z.r z.y) := by
      unfold x y
      rw [hf.eq_if (rep (π i)) i (hr _)]

    refine ⟨fun b => (e b).room w, {
      common_rect := ?_
      common_p b b' := (law b P).map_eq.trans (law b' P).map_eq.symm
      prob b := (e b).prob
      close b := (e b).lights.close (e b).flat (e b).mass hη hk.ticket.pp_le hk.ticket.close
      raw := ?_
      seed := ?_
      raw_reads := ?_
      beam_reads := ?_ }⟩
    · intro b b' z s hs
      exact (e b).common (e b') (fun z hz hz' => by
        unfold x y
        rw [hz, hz', hk.ticket.common (rep b) (rep b')]) w z hs
    · intro b
      have l := law b R
      rw [norm_R, hk.ticket.rr, Real.toNNReal_one] at l
      exact l
    · intro b
      have l := law b Y
      rw [norm_Y] at l
      exact l
    · intro i f z hz
      refine (e _).raw w ?_ hz
      intro t ht
      rw [leg]
      simp only [mul, v, sup_eq_left.mpr ht.le, MulZeroClass.mul_zero, MulOneClass.mul_one]
      rw [hk.ticket.raw_eq i t ht.le]
      exact hf.sees i t ht.le

    · intro i z
      have hp : 0 ≤ k.σ * k.t.price := mul_nonneg hk.active.scale.le
        (hk.active.tolerance.le.trans (hk.ticket.price_allowed _ le_rfl).1)
      have r : k.surge.beam i = x (π i) (Y.v.mul (k.σ * k.t.price)) := by
        rw [leg]
        simp only [mul, v, sup_eq_left.mpr hp, MulZeroClass.mul_zero, MulOneClass.mul_one]
        rw [mul_comm k.σ]
        rfl
      rw [r]
      exact (e _).beam w z hp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
