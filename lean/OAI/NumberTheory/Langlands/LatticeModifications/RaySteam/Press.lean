module

public import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.API
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.ThermalMaps
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Replaying a split at finite stages

We prove `Press` from `Seam` and `FiniteAPI` by opening up the state before extraction.
Here the larger state becomes digit tensor background by a relabeling
compatible with rows. Sensors also factor. This gives `Layout.pair`.
For `Layout.short`, the proposed row splits on digit can be replayed
at short durations. Since the background runs along a ray, it exactly
absorbs its sensor interpolations by shortening duration and applying
row longitude shifts; thus only the digit distance remains.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam

open Lab EN Compression

section

variable {H : Geo finiteKit} {I : Type} [Fintype I]

/-! ## Geometry with split background -/

section Replay

variable {L D B : Lab finiteKit} {l d b : I → Lab finiteKit}
variable {p : Parts L l} {q : Parts D d} {r : Parts B b}
variable {e : ∀ i, Gate (l i) ((d i).prod (b i))}
variable {X : State H L} {x : State H D} {w : ∀ i, State H (b i)}

lemma sensor_after (p : Parts L l) (q : Parts D d) (r : Parts B b) (h : I → ℝ) :
    push (p.congrGate (q.prod r) e) (sensor H p h) = sensor H q h ⊗ₑ sensor H r h := by
  unfold sensor
  rw [push_tensPi]
  simp only [push_anchor, anchor_prod, tensPi_prod]

lemma replay_pair (hX : push (p.congrGate (q.prod r) e) X = x ⊗ₑ tensPi r w) (h : I → ℝ) :
    pairing X (sensor H p h) = pairing x (sensor H q h) + ∑ i, h i * lon (w i) := by
  rw [← pairing_push (p.congrGate (q.prod r) e), sensor_after, hX, pairing_tens]
  unfold sensor
  rw [pairing_tensPi]
  simp only [pairing_anchor]

-- Compare (1) sensor interpolation with unextracted input and
-- (2) tensor of longitude-shifted row inputs. Change coordinates
-- on both: each becomes "digit analogue tensor background".
-- If the background interpolation matches exactly, only the
-- distance on digit remains.
lemma replay_dist (hX : push (p.congrGate (q.prod r) e) X = x ⊗ₑ tensPi r w)
    {Y : ∀ i, State H (l i)} {z : ∀ i, State H (d i)} {v : ∀ i, State H (b i)}
    (hY : ∀ i, push (e i) (Y i) = z i ⊗ₑ v i) {s : ℝ}
    (hv : ∀ i a, interp (anchor H _ a) (w i) s = warm (v i) ((1 - s) * a))
    (h : I → ℝ) :
    dist (interp (sensor H p h) X s) (tensPi p fun i => warm (Y i) ((1 - s) * h i)) =
      dist (interp (sensor H q h) x s) (tensPi q fun i => warm (z i) ((1 - s) * h i)) := by
  rw [← dist_push (p.congrGate (q.prod r) e), push_interp, sensor_after, hX, interp_tens,
    push_tensPi]
  simp only [push_warm, hY, warm_tens, tensPi_prod]
  unfold sensor
  rw [interp_tensPi]
  simp only [hv, dist_tens_tens_right]

end Replay

/-! ## Opening up one input -/

section Row

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {D : ALab finiteKit}
variable {M R P : Lab finiteKit} {m : Msg ι B M} {J : Mark ι B D}
variable {s : Stage ι B} {e : Gate s.a.C.lab (R.prod (D.lab.prod P))}

-- First use the coordinate change in the definition of stage input,
-- then chart the catalyst into factors R, digit and P (using the
-- given gate); separate out digit vs. everything else (background).
def unzip {d : Lab finiteKit} (s : Stage ι B) (m : Msg ι B M)
    (e : Gate s.a.C.lab (R.prod (d.prod P))) :
    Gate ((s.a.C.lab.prod s.b.noise.lab).prod M)
      (d.prod ((R.prod P).prod (s.b.noise.lab.prod M))) :=
  ((s.coord m).trans ((e.trans (.swap12 ..)).prod (.refl _))).trans (.assoc ..)

def bg (s : Stage ι B) (m : Msg ι B M) (R P : Lab finiteKit) (T : ℝ) :
    State H ((R.prod P).prod (s.b.noise.lab.prod M)) :=
  (anchor H R T ⊗ₑ 0) ⊗ₑ s.b.state H m.smooth T

lemma unzip_input [Control H] (he : s.a.IsChart J e)
    {x : State H D.lab} {T : ℝ} (hx : Caps D x 0 T) :
    push (unzip s m e) (s.input m J T x) = x ⊗ₑ bg s m R P T := by
  rw [unzip, Stage.input, push_trans, push_trans, push_push_symm, push_prod,
    push_refl, push_trans, he.push_signal hx, push_swap12, push_assoc]
  rfl

lemma bg_lon [Control H] (he : s.a.IsChart J e) {T : ℝ} (hT : 0 ≤ T) :
    lon (bg (H := H) s m R P T) = lon (s.input (H := H) m J T 0) := by
  rw [← lon_push (unzip s m e) (s.input ..),
    unzip_input he ((caps_zero H D).mono le_rfl hT), lon_tens, lon_zero, zero_add]

omit [AddCommGroup B] in
lemma bg_interp {w T t : ℝ} (g : Good H w) (hT : 0 ≤ T) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (a : ℝ) :
    interp (anchor H _ a) (bg s m R P T) t = warm (bg s m R P (t*T)) ((1-t) * a) := by
  obtain ⟨hr, hz⟩ := g.state_ray s.b m.smooth
  let b := bg (H := H) s m R P
  have b0 : b 0 = 0 := by simp only [b, bg, anchor_zero, hz, zero_tens_zero]
  have hb : interp (b 0) (b T) t = b (t*T) := by
    unfold b bg
    rw [interp_tens, interp_tens, interp_self, interp_anchor _ _ _ _ t0 t1,
      hr.interp le_rfl hT t0 t1, mul_zero, zero_add]
  rw [anchor, ← b0]
  simpa only [hb, warm_zero, mul_zero, add_zero] using interp_warm (b 0) (b T) a 0 t0 t1

end Row

/-! ## Opening up a whole product (digit state need not factor) -/

section Rows

variable {ι : Type} [Fintype ι] {D : I → ALab finiteKit} {M R P : I → Lab finiteKit}
variable {m : ∀ i, Msg ι Unit (M i)} {J : ∀ i, Mark ι Unit (D i)}
variable {s : I → Stage ι Unit}
variable {e : ∀ i, Gate (s i).a.C.lab ((R i).prod ((D i).lab.prod (P i)))}

abbrev bgParts (s : I → Stage ι Unit) (M R P : I → Lab finiteKit) :=
  ((Parts.fpi R).prod (.fpi P)).prod ((Box.components (fun i => (s i).b)).prod (.fpi M))

lemma bg_pi (hn : ∀ i, (m i).smooth = none) (T : ℝ) :
    bg (H := H) (Stage.pi s) (Msg.pi m) (.fpi R) (.fpi P) T =
      tensPi (bgParts s M R P) (fun i => bg (s i) (m i) (R i) (P i) T) := by
  unfold bg bgParts
  erw [tensPi_prod, tensPi_prod, tensPi_anchor, tensPi_zero]
  -- The remaining factor is as in StagePi.lean's state_pi.
  simp only [hn, Msg.pi_smooth, Box.state]
  erw [tensPi_prod, tensPi_zero, Box.thermal_pi]
  rfl

-- Check coordinatewise that our relabeling on the product is rowwise.
lemma unzip_pi :
    unzip (Stage.pi s) (Msg.pi m)
        ((Parts.fpi _).congrGate
          ((Parts.fpi R).prod ((Parts.fpi (labels D)).prod (.fpi P))) e) =
      (Stage.piParts s M).congrGate
        ((Parts.fpi (labels D)).prod (bgParts s M R P))
        (fun i => unzip (s i) (m i) (e i)) := by
  apply Gate.ext
  intro x
  let q := (Parts.fpi (labels D)).prod (bgParts s M R P)
  apply q.bij.injective
  funext i
  refine Eq.trans ?_ (Parts.get_congrGate (Stage.piParts s M) q _ i x).symm
  let y := (Stage.pi s).coord (Msg.pi m) x
  let tail := ((Box.components (fun i => (s i).b)).prod (.fpi M)).get i y.2
  -- For the catalyst component use the congrGate formula for the product chart.
  -- Reindexing the box noise and the stage's coordinate shift is definitional.
  exact congrArg (fun z => (z.2.1, (z.1, z.2.2), tail))
    (Parts.get_congrGate (.fpi _)
      ((Parts.fpi R).prod ((Parts.fpi (labels D)).prod (.fpi P))) e i y.1)

-- Form the single combined stage and open as in unzip_input.
-- Here we see it really as one stage to allow arbitrary capped x!
-- Use the combined chart. Thus by unzip_pi we're relabeling rowwise;
-- and by bg_pi the background factors into row backgrounds.
lemma opened [Control H] (hn : ∀ i, (m i).smooth = none)
    (he : ∀ i, (s i).a.IsChart (J i) (e i))
    {T : ℝ} {x : State H (ALab.fpi D).lab} (hx : Caps (.fpi D) x 0 T) :
    push ((Stage.piParts s M).congrGate
        ((Parts.fpi (labels D)).prod (bgParts s M R P))
        (fun i => unzip (s i) (m i) (e i)))
      ((Stage.pi s).input (Msg.pi m) (Mark.pi J) T x) =
        x ⊗ₑ tensPi (bgParts s M R P) (fun i => bg (s i) (m i) (R i) (P i) T) := by
  erw [← unzip_pi, unzip_input (Catalyst.IsChart.pi he) hx, bg_pi hn]
  rfl

omit [Fintype ι] in
lemma full_pi (hf : ∀ i, (s i).Full (m i).σ) :
    (Stage.pi s).Full (Msg.pi m).σ := by
  intro x hx h
  funext i
  exact hf i (combine.symm x i) (mem_grid.mpr fun j => mem_grid.mp hx ⟨i, j⟩) (congrFun h i)

end Rows

end

public theorem press [FiniteAPI] (seam : Seam) : Press := by
  rintro I ι _ _ H w M D m J s T B x g hm hj hn hs hf hT hB ⟨u, hu, huB⟩ hx emits
  have := g.control
  choose R P e he using fun i => (hs i).covers.exists_chart (hj i)
  have op := opened hn he hx
  refine seam (A := (Stage.pi s).a.C) (N := (Stage.pi s).b.noise)
    (a := fun i => (s i).a.C) (n := fun i => (s i).b.noise)
    (pa := .fpi (fun i => (s i).a.C.lab)) (pn := Box.components (fun i => (s i).b))
    g hT hB hx emits ?_
  constructor
  · intros _ _ _; rfl
  · intros _ _ _; rfl
  · exact (FiniteAPI.stages ⟨g, Msg.Valid.pi hm, Mark.Valid.pi hj, hx⟩
      (Stage.Valid.pi hs)).ready (full_pi hf)
  · intro h
    simp only [sub_add_cancel]
    refine (replay_pair op h).trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
    exact fun i _ => congrArg (h i * ·) (bg_lon (he i) hT.le)
  · refine ⟨min 1 (u / T), ⟨by positivity, min_le_left ..⟩, ?_⟩
    rintro t ⟨t0, ht⟩ z hz
    obtain ⟨t1, tu⟩ := le_min_iff.mp ht
    exact ⟨(fun i => (s i).input (m i) (J i) _ (z i)),
      fun i => huB _ ⟨by positivity, (le_div_iff₀ hT).mp tu⟩ i _ (hz i),
      replay_dist op (fun i => unzip_input (he i) (hz i))
        (fun _ => bg_interp g hT.le t0.le t1)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam
