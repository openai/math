module
public import OAI.NumberTheory.RankCircuits.Crystal.Occlusion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth

open scoped Foggy

@[internal] def OreM (b : FlareUp) : Obj := ★(Square b.Order)
@[internal] def Leather (b : FlareUp) : Obj := ★(Suede b.Order)

variable {b : FlareUp}

@[internal] def oreEntry (X : OreM b) (i j : Legs) : Ore b := ★(X i j)
instance : CoeFun (OreM b) (fun _ => Legs → Legs → Ore b) := ⟨oreEntry⟩
instance : Mul (OreM b) := ⟨fun X Y => ★(X * Y)⟩

@[internal] def valM (X : OreM b) : PlaneM := ★(X.map b.cast)

lemma valM_mul (X Y : OreM b) : valM (X*Y) = valM X * valM Y := by
  standardize; exact Matrix.map_mul ..
lemma valM_entry (X : OreM b) (i j) : valM X i j = coin (X i j) := by standardize; rfl

def ramp {R} [Zero R] [One R] (x : R) : Square R := !![1,0; x,1]

@[internal] def incline (x : Ore b) : OreM b := ★(ramp x)

lemma valM_incline (x : Ore b) : valM (incline x) = slant (coin x) := by
  standardize
  ext i j; fin_cases i <;> fin_cases j <;> simp [ramp]

@[internal] def skirt (p : ℕˢ) (w : Leather b) : OreM b := ★(w.mat p)

def trimP (b : Burst) (A : Square ℂ) (r : ℝ) (p : ℕ) (w : Suede b.Order) :=
  let t := 1 + Real.sqrt b.q
  Tucked ((w.mat p).map b.cast - (p : ℂ)^3 • A) (24*(p*(10*r^2)+t)^2*t)

open Classical in
def trim (b : Burst) (A : Square ℂ) (r : ℝ) (p : ℕ) : Suede b.Order :=
  if h : ∃ w, trimP b A r p w then h.choose else ⟨0,0,0,0⟩

lemma trim_good (b A r p) (ha : Tucked A r) (hd : A.det = 1) (hr : 1 ≤ r) :
    Tucked (((trim b A r p).mat p).map b.cast - (p : ℂ)^3 • A)
      (24 * (p*(10*r^2) + (1 + Real.sqrt b.q))^2 * (1 + Real.sqrt b.q)) := by
  have h : ∃ w, trimP b A r p w := by
    obtain ⟨w,hw⟩ := round_cup b.cast b.dense ha hd hr p
    exact ⟨w, by unfold trimP; simpa using hw.neg⟩
  rw [trim, dite_eq_left h]
  exact h.choose_spec

@[internal] def itrim (b : FlareUp) (A : PlaneM) (r : ℝˢ) (p : ℕˢ) : Leather b :=
  ★(trim b A r p)

lemma itrim_good (b A r p) (bd : ∀ i j, hnorm ((A : PlaneM) i j) ≤ r)
    (hd : hdet A = 1) (hr : 1 ≤ r) (i j) :
    hnorm (valM (skirt p (itrim b A r p)) i j - ((p:ℝˢ):ℂˢ)^3 * A i j) ≤
      24 * ((p : ℝˢ) * (10*r^2) + (1+normRoot b))^2 * (1+normRoot b) := by
  standardize with bd hd hr
  push_cast
  exact trim_good b A r p bd hd hr i j

@[internal] def shoeLeather (E : EC.Env) (b : FlareUp) (u : ℝˢ) (f : Foot) : Leather b :=
  itrim b (satin b u f) (expU 5121) (stepN E)

@[internal] def tread (E : EC.Env) (b : FlareUp) (u : ℝˢ) (f : Foot) :=
  skirt (stepN E) (shoeLeather E b u f)

variable {f : Foot} {c d : Clocks} {z w u : ℝˢ}

@[internal] def factor (E : EC.Env) : ℂˢ := ((step E:ℂˢ)^3)⁻¹

lemma factor_norm (E) : hnorm (factor E) = (step E ^ 3)⁻¹ := by
  standardize; simp

lemma Tour.mesh_satin (t : Tour f c z d w) (h : Flashes b u) (E) :
    Mesh shearBase (factor E • valM (tread E b u f)) (satin b u f) := by
  have sm := t.satin_mesh h
  have bd : ∀ i j, hnorm (satin b u f i j) ≤ expU 5121 := fun i j => by trop [sm i j]
  intro i j
  have size :
      hnorm (valM (tread E b u f) i j - (step E:ℂˢ)^3 * satin b u f i j) ≤
        24 * (step E * (10*(expU 5121)^2) + (1+normRoot b))^2 * (1+normRoot b) := by
    exact itrim_good b (satin b u f) (expU 5121) (stepN E) bd (t.fits.satin_det h)
      (by trop) i j
  refine ⟨(sm i j).1, ?_⟩
  have sc : factor E * (step E:ℂˢ)^3 = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast (show step E ≠ 0 by trop)))
  rw [HMatrix.smul_apply, ← one_mul (satin b u f i j), ← sc, mul_assoc, ← mul_sub]
  trop [factor_norm E]

lemma Tour.mesh_silken (t : Tour f c z d w) (h : Flashes b u) (E) :
    Mesh shoeScale (wrap lasting lasting (factor E • valM (tread E b u f))) (silken b u f) := by
  have v := (t.mesh_satin h E).wrap lasting_strand lasting_strand
  rw [wrap_satin] at v
  exact v.descend (t.silken_mesh h) (by trop)

/-- Effective lift of target shifts in unsheared ignition frames. -/
@[internal] def hike (E : EC.Env) (b : FlareUp) (u : ℝˢ) (f : Foot) (z w : ℝˢ) :=
  incline (slantOre b u (src f) z) * tread E b u f * incline (-slantOre b u (dst f) w)

lemma factor_triple (X Y Z : PlaneM) (r : ℂˢ) :
    r • (X*Y*Z) = X * (r • Y) * Z := by standardize; simp

lemma Tour.mesh_hike (t : Tour f c z d w) (h : Flashes b u) (E) :
    Mesh shoeScale
      (wrap (tempo c) (tempo d) (wrap lasting lasting (factor E • valM (hike E b u f z w))))
      (wrap (lace b u (src f)) (lace b u (dst f)) (incM (gait f c z d w))) := by
  rw [inc_gait, wrap_comm (lace ..)]
  refine Mesh.wrap ?_ t.room.tempo t.room'.tempo
  have v := ((h.slant_mesh t.room.2 (src f)).mul (t.mesh_silken h E)).mul
    (h.slant_inv_mesh t.room'.2 (dst f))
  rw [silken, wrap_mul lasting_strand.ne, wrap_mul lasting_strand.ne,
    wrap_mul (h.strand _ 1).ne, wrap_mul (h.strand _ 1).ne] at v
  rwa [hike, valM_mul, valM_mul, valM_incline, valM_incline, coin_neg, factor_triple]

@[internal] def phase (b : FlareUp) (u : ℝˢ) (f : Foot) (j : Legs) :=
  lace b u (src f) j / lace b u (dst f) j

lemma Flashes.phase_tinsel (h : Flashes b u) (f j) : Tinsel (phase b u f j) := by
  rw [phase, div_eq_mul_inv]; exact (h.tinsel _ _).mul (h.tinsel _ _).inv

lemma Fits.wrap_gait (t : Fits f c z d w) (b u i j) :
    wrap (lace b u (src f)) (lace b u (dst f)) (incM (gait f c z d w)) i j =
      phase b u f j * gait f c z d w i j := by
  rw [wrap_apply, incM_apply, phase]
  by_cases eq : turn f = 1
  · by_cases e : i=j
    · rw [e]
    · rw [t.gait_one eq, show (1 : RealM) i j = 0 by standardize with e; simp [e]]
      simp
  · rcases foot_cases f with ⟨L,rfl⟩ | rfl | rfl
    · simp [lace_main]
    · exact (eq turn_outwards).elim
    · exact (eq turn_inwards).elim

lemma Tour.near_hike (t : Tour f c z d w) (h : Flashes b u) (E i j) :
    NearSide shoeScale
      ((speed E c d i j : ℂˢ) * coin (hike E b u f z w i j))
      (phase b u f j * gait f c z d w i j) := by
  have v := t.mesh_hike h E i j
  rwa [t.fits.wrap_gait, factor, speed_entry, valM_entry] at v

end OAI.NumberTheory.RankCircuits.Crystal.Deck
