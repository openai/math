module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Precision
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
public import OAI.NumberTheory.Langlands.EN.CapDefs
import OAI.NumberTheory.Langlands.SensorScript
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Window shear tests for panels

Apply desk logic at each price. Includes the scalar braid and binary
multiplication (whole-plane PL version) of W3.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open EN Bose

section Desk

variable {K : Type} [Field K] {T : Thermal K} {X : Lab finiteKit}
  {i : Index} {w : T.Sample i} {B : Body}

private lemma full (A : ALab finiteKit) {d : T.Desk i w (X.prod A.lab)}
    (h : d.Has B Prod.fst) (u : X.Map A.lab) :
    (d.Has B Prod.snd ↔ d.Has B id) ∧
    (d.Has B (Prod.snd ∘ shear A u) ↔ d.Has B id) :=
  ⟨⟨fun g => h.pair g, fun g => g.comp Prod.snd⟩,
    ⟨fun g => (h.pair g).full (shear A u).injective, fun g => g.comp (Prod.snd ∘ shear A u)⟩⟩

private def Fixes (A : ALab finiteKit) (u : X.Map A.lab)
    (x : Panel T X) (y : Panel T A.lab) (i : Index) (w : T.Sample i) : Prop :=
  (x.prod y).Agree ((x.prod y).gate (shear A u).symm) i w

variable [ReadAPI] (A : ALab finiteKit) (u : X.Map A.lab)
  {x : Panel T X}
  {P : T.Desk i w (X.prod A.lab) → (X.prod A.lab → X) → Prop}

private lemma fixesBody (sx : Script x P)
    (hb : ∀ d, P d Prod.fst → d.Has B Prod.fst) :
    Fixes A u x (T.body A.lab B) i w := by
  refine ⟨rfl, (sx.prod (Script.body i w A.lab B)).invariant _ ?_⟩
  intro d
  refine and_congr_right (a := P d Prod.fst) fun hp => ?_
  obtain ⟨h,k⟩ := full A (hb d hp) u
  exact h.trans k.symm

/-- Abstract carry: the difference of target observations is
readable by source, up to an error computed by common taps. -/
private lemma fixesSensor [ChordAPI] (sx : Script x P)
    {q} {z : T.Tag → A → K} (hz : T.Slot q z)
    {f : ℂ → ℝ} {a c} (hf : Band a c f)
    {s : ℝ} (hs : ∀ v, f v ≤ s)
    (r : X.prod A.lab → K)
    (carry : ∀ l : X.prod A.lab, (T.τ i w).charge
      (z (T.tag i w) ((shear A u l).2) - z (T.tag i w) l.2 - r l) ≤ ↑(-s/i.b))
    (compute : ∀ d, P d Prod.fst →
      d.Has B Prod.fst ∧ d.Can (fun v => B v + f v) r) :
    Fixes A u x (T.sensorOne A.lab B f z) i w := by
  refine ⟨rfl, (sx.prod (Script.sensorOne i w hz B hf)).invariant _ ?_⟩
  intro d
  refine and_congr_right (a := P d Prod.fst) fun hp => ?_
  obtain ⟨hb,hr⟩ := compute d hp
  let y := z (T.tag i w)
  let m := Prod.snd ∘ shear A u
  change d.Has B Prod.snd ∧ d.Can _ (y ∘ Prod.snd) ↔ d.Has B m ∧ d.Can _ (y ∘ m)
  obtain ⟨h,k⟩ := full A hb u
  rw [h, k]
  refine and_congr_right fun ht => Desk.Can.translate ?_
  have err := ht.bonus (y := y ∘ m - y ∘ Prod.snd - r) carry
  simpa only [sub_add_cancel] using (err.mono (hf.inBand B).pl
    (fun v => add_le_add le_rfl (hs v))).add hr

end Desk

public section

namespace Input

variable [SensorAPI] [ThreadAPI] [PictureAPI]
  {K : Type} {G : Geo finiteKit} {X : Lab finiteKit}

section

variable [Field K] {T : Thermal K} (C : Input T G)
  (A : ALab finiteKit) (u : X.Map A.lab)

private lemma emit_of_fixes {x : Panel T X} {z : Panel T A.lab}
    (hx : x.Valid C.M) (hz : z.Valid C.M) (h : ∀ i w, Fixes A u x z i w) :
    Emit A u (C.showPanel x) (C.showPanel z) := by
  have hp := (C.M.sensorLaw.prod hx hz).1
  rw [Emit, push_eq_iff, ← C.pictureLaw.show_prod hx hz,
    ← C.pictureLaw.show_gate hp]
  exact congrArg (C.beam.wk _) (hp.eq_of_agree (C.M.sensorLaw.gate hp _).1 h)

variable [ReadAPI]

lemma emit_body {B D : Body} (hle : ∀ v, D v ≤ B v) :
    Emit A u (C.showPanel (T.body X B)) (C.showPanel (T.body A.lab D)) :=
  C.emit_of_fixes A u (C.M.sensorLaw.body_valid X B) (C.M.sensorLaw.body_valid A.lab D)
    (fun i w => fixesBody A u (Script.body i w X B) (fun _ h => h.mono hle))

lemma emit_low [ChordAPI] (B : Body) {y : T.Tag → X → K} {q} (hy : T.Slot q y)
    {g : ℂ → ℝ} {a} (hg : Band a (q*a) g) :
    Emit A u (C.showPanel (T.sensorOne X B g y)) (C.showPanel (T.body A.lab B)) :=
  C.emit_of_fixes A u (C.M.sensorLaw.validOne X hy B hg) (C.M.sensorLaw.body_valid A.lab B)
    (fun i w => fixesBody A u (Script.sensorOne i w hy B hg) (fun _ h => h.1))

end

variable [ReadAPI] [ChordAPI] [NormedField K] {T : Thermal K} (C : Input T G)
  (cal : T.Calibrated)
  (A : ALab finiteKit)
  {z : T.Tag → A → K} {q'} (hz : T.Slot q' z)
  {f : ℂ → ℝ} {a} (hf : Band a (q'*a) f)
  {d : ℝ} (hd : ∀ v, f v ≤ d)

include cal hz hf hd

lemma emit_ceiling {B D : Body} (hle : ∀ v, D v + f v ≤ B v)
    (carry : ∀ i a b, ‖z i (a+b) - z i a - z i b‖ ≤ Real.exp (-d)) :
    Emits A (C.showPanel (T.body A.lab B)) (C.showPanel (T.sensorOne A.lab D f z)) := by
  refine C.emit_of_fixes A _ (C.M.sensorLaw.body_valid ..) (C.M.sensorLaw.validOne _ hz D hf)
    fun i w => fixesSensor A _ (Script.body i w _ B) hz hf hd (z (T.tag i w) ∘ Prod.fst)
      (fun _ => cal.charge_le (carry _ _ _) i w) fun _ h => ?_
  have read := h.can _ ((hz i w).abs_le ())
  exact ⟨h.mono (fun v => (le_add_of_nonneg_right (hf.nonneg v)).trans (hle v)),
    read.mono (hf.inBand D).pl hle⟩

lemma emit_braid (u : X.Map A.lab)
    {y : T.Tag → X → K} {q} (hy : T.Slot q y)
    {g : ℂ → ℝ} {r} (hg : Band r (q*r) g)
    {k} (c : K) (hc : ‖c‖ ≤ Real.exp (-k))
    {B D : Body} (hb : ∀ v, D v ≤ B v) (hle : ∀ v, D v + f v ≤ B v + g v + k)
    (carry : ∀ i x a, ‖z i (a+u x) - z i a - c * y i x‖ ≤ Real.exp (-d)) :
    Emit A u (C.showPanel (T.sensorOne X B g y)) (C.showPanel (T.sensorOne A.lab D f z)) :=
  C.emit_of_fixes A u (C.M.sensorLaw.validOne X hy B hg) (C.M.sensorLaw.validOne _ hz D hf)
    (fun i w => fixesSensor A u (Script.sensorOne i w hy B hg) hz hf hd
      (c • (y (T.tag i w) ∘ Prod.fst)) (fun _ => cal.charge_le (carry _ _ _) i w)
      (fun _ h => ⟨h.1.mono hb, (h.2.scale c k (cal.charge_le hc i w)).mono (hf.inBand D).pl hle⟩))

lemma emit_product {Y : Lab finiteKit} (u : (X.prod Y).Map A.lab)
    {y : T.Tag → X → K} {q} (hy : T.Slot q y)
    {j : T.Tag → Y → K} {m} (hj : T.Slot m j)
    {g h : ℂ → ℝ} {r s} (hg : Band r (q*r) g) (hh : Band s (m*s) h)
    (B : Body)
    (hle : ∀ v w, B (v+w) + f (v+w) ≤ B v + g v + (B w + h w))
    (carry : ∀ i x t a, ‖z i (a+u (x,t)) - z i a - y i x * j i t‖ ≤ Real.exp (-d)) :
    Emit A u
      (C.showPanel (T.sensorOne X B g y) ⊗ₑ C.showPanel (T.sensorOne Y B h j))
      (C.showPanel (T.sensorOne A.lab B f z)) := by
  have h₁ := C.M.sensorLaw.validOne _ hy B hg
  have h₂ := C.M.sensorLaw.validOne _ hj B hh
  rw [← C.pictureLaw.show_prod h₁ h₂]
  refine C.emit_of_fixes A u (C.M.sensorLaw.prod h₁ h₂).1
    (C.M.sensorLaw.validOne _ hz B hf) fun i w => ?_
  exact fixesSensor A u ((Script.sensorOne i w hy B hg).prod (Script.sensorOne i w hj B hh))
    hz hf hd (fun l => y (T.tag i w) l.1.1 * j (T.tag i w) l.1.2)
    (fun _ => cal.charge_le (carry _ _ _ _) i w)
    (fun _ hp => ⟨hp.1.1.pair hp.2.1, hp.1.2.mul hp.2.2 (hf.inBand B).pl hle⟩)

end Input
end
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
