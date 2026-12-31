module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Calibration
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Chime
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMPoint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape

/-!
# Songs and scores

Fixed data in the application of angular synthesis to Tiles and
to chamber pitch. Geometry here takes place on the *upstairs*
compact group; in actual scenes we work via lifts.

* Song: song to be recorded; its meridian for CM synthesis.
* Score: vector coordinates on the mask (or whole compact group),
  radial exponent, orientation. Played across many levels.
* Exact calibration, rotation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Angular Real _root_.NumberField
open scoped Meridian

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

structure Song where
  M : Meridian K
  τ : URep K
  n : ℕ
  freq : Fin n → ℤ

variable {K}

namespace Song

variable (S : Song K)

abbrev H := Border S.M

lemma index : S.H.index = 2 := (galMask.index ..).trans S.M.index

open Classical in
def path (g x : K) : S.H :=
  if h : g⁻¹*x ∈ S.H then ⟨_, h⟩ else 1

lemma path_val {g x} (h : g⁻¹*x ∈ S.H) :
    (S.path g x).val = g⁻¹*x := by rw [path, dite_eq_left h]

def phase (g x : K) : ℂ := S.M.c (S.path g x)

lemma norm_phase (g x) : ‖S.phase g x‖ = 1 := S.M.norm _

lemma norm_power (g x) (m : ℤ) : ‖S.phase g x ^ m‖ = 1 := by
  rw [norm_zpow, norm_phase, one_zpow]

structure Valid [Stabilizers K] [PeriodRings] : Prop where
  admits : S.M.Valid
  sung : Sung S.τ S.M.c S.freq

end Song

structure Score (S : Song K) where
  d : ℕ
  wide : ∀ i, |S.freq i| ≤ d
  pos : Side
  D : Subgroup K
  sub : S.H ≤ D
  V : Outline S.τ D
  O : Organ V.r S.freq

variable {S : Song K}

namespace Score

variable (C : Score S) {N k : ℕ}

abbrev r := C.V.r

def rate : Side → ℝ
 | .low => -C.d
 | .high => C.d

/-- Time scaling. -/
def scale (s : Side) (t : ℝ) := exp (C.rate s*t)

def ray (s : Side) (z : TimeGroup K) := C.scale s z.1.toAdd • C.V.v z.2

def α (g : K) (z : TimeGroup K) (i : Fin S.n) : ℂ :=
  C.scale C.pos z.1.toAdd * S.phase g z.2 ^ S.freq i

def orient (i : Fin S.n) : ℤ :=
  if C.pos = .low then -S.freq i else S.freq i

lemma oriented (i) : |C.orient i| ≤ C.d := by
  unfold orient; split <;> simpa using C.wide i

def β (hr : N ∣ 5^k) (g x : K) (i : Fin S.n) : (Tint N)ˣ :=
  let a := digit S.M hr C.d (C.orient i) (S.path g x)
  if C.pos = .low then a⁻¹ else a

def packet (hr : N ∣ 5^k) (g : K) (z : TimeGroup K) : Packet N S.n :=
  ⟨C.α g z, C.β hr g z.2⟩

lemma scale_pos (s t) : 0 < C.scale s t := exp_pos _

lemma scale_inv (s t) : (C.scale s t)⁻¹ = C.scale s.flip t := by
  unfold scale
  rw [← exp_neg]
  cases s <;> simp [rate]

lemma norm_α (g z i) : ‖C.α g z i‖ = C.scale C.pos z.1.toAdd := by
  rw [α, norm_mul, S.norm_power, Complex.norm_real, Real.norm_of_nonneg (C.scale_pos _ _).le,
    mul_one]

lemma bounded (hr : N ∣ 5^k) (g : K) (z : TimeGroup K) {L : ℝ}
    (h : ∀ s, C.scale s z.1.toAdd ≤ exp L) :
    (C.packet hr g z).Bounded L := by
  constructor
  · intro i
    refine norm_pos_iff.mp ?_
    change 0 < ‖C.α g z i‖
    rw [norm_α]; apply scale_pos
  · exact fun i => (C.norm_α g z i).trans_le (h _)
  · intro i; change ‖(C.α g z i)⁻¹‖ ≤ _
    rw [norm_inv, norm_α, scale_inv]
    exact h _

lemma model (hr : N ∣ 5^k) (g : K) (z : TimeGroup K) (s : Side) :
    (if s = C.pos then (C.packet hr g z).A C.O.ω else (C.packet hr g z).B C.O.ω) =
      (C.scale s z.1.toAdd • C.O.wave (S.phase g z.2)).ofLp := by
  split
  · subst s; exact funext fun i => (C.O.scaled _ (S.norm_phase ..) i).symm
  · rename_i h
    have : s = C.pos.flip := by cases s <;> cases e : C.pos <;> simp_all
    rw [this, ← C.scale_inv]
    exact funext fun i => (C.O.scaled_inv _ (S.norm_phase ..) i).symm

/-- Low-to-high displacement w. Relation between locations ordered
negative to positive. -/
def forward (w : TimeGroup K) := if C.pos = .low then w⁻¹ else w

lemma shift_mem {x y w : TimeGroup K} (e : y = x * C.forward w)
    {g : K} (hx : g⁻¹*x.2 ∈ S.H) (hy : g⁻¹*y.2 ∈ S.H) : w.2 ∈ S.H := by
  rw [e, Prod.snd_mul, ← mul_assoc] at hy
  have h := (S.H.mul_mem_cancel_left hx).mp hy
  by_cases t : C.pos = .low <;> simpa [forward, t] using h

lemma shift_scale {x y w : TimeGroup K} (e : y = x * C.forward w) :
    C.scale C.pos y.1.toAdd =
      exp (C.d * w.1.toAdd) * C.scale C.pos x.1.toAdd := by
  unfold scale
  rw [← exp_add, e]
  congr 1
  cases t : C.pos <;> simp [forward, t, rate] <;> ring

lemma shift_pow {x y w : TimeGroup K} (e : y = x * C.forward w)
    {g : K} (hx : g⁻¹*x.2 ∈ S.H) (hy : g⁻¹*y.2 ∈ S.H) :
    S.path g y.2 = S.path g x.2 *
      let z : S.H := ⟨_, C.shift_mem e hx hy⟩
      if C.pos = .low then z⁻¹ else z := by
  apply Subtype.ext
  rw [S.path_val hy, Subgroup.coe_mul, S.path_val hx, mul_assoc]
  dsimp only
  by_cases t : C.pos = .low <;> simp [e, forward, t]

lemma shift_α {x y w : TimeGroup K} (e : y = x * C.forward w)
    {g : K} (hx : g⁻¹*x.2 ∈ S.H) (hy : g⁻¹*y.2 ∈ S.H) (i : Fin S.n) :
    C.α g y i = (exp (C.d * w.1.toAdd) *
      S.M.c ⟨_, C.shift_mem e hx hy⟩ ^ C.orient i) * C.α g x i := by
  unfold α Song.phase
  rw [C.shift_scale e, Complex.ofReal_mul, C.shift_pow e hx hy, map_mul, mul_zpow]
  by_cases t : C.pos = .low <;> simp only [orient, t, ite_true, ite_false, map_inv, inv_zpow, zpow_neg] <;> ring

lemma shift_β (hr : N ∣ 5^k) {x y w : TimeGroup K} (e : y = x * C.forward w)
    {g : K} (hx : g⁻¹*x.2 ∈ S.H) (hy : g⁻¹*y.2 ∈ S.H) (i : Fin S.n) :
    C.β hr g y.2 i =
      digit S.M hr C.d (C.orient i) ⟨_, C.shift_mem e hx hy⟩ * C.β hr g x.2 i := by
  unfold β
  rw [C.shift_pow e hx hy, map_mul]
  by_cases t : C.pos = .low
  · simp [t]
  · simp [t, mul_comm]

lemma branches [Stabilizers K] [PeriodRings] (hS : S.Valid)
    (hr : N ∣ 5^k) (g h : K) (t : ℝ) (ht : 0 ≤ t) {L : ℝ} (hL : 0 ≤ L) :
    ∃ a : Bool → Fin S.n → GaussianInt,
      (∀ e i, ‖(a e i : ℂ)‖ ≤ exp L ∧ IsUnit (reduceTint N (a e i))) ∧
      ∀ (x y w : TimeGroup K), y = x * C.forward w →
        g⁻¹*x.2 ∈ S.H → g⁻¹*y.2 ∈ S.H →
        w.1.toAdd = t → IsConj w.2 h →
        exp (C.d*t) ≤ exp L →
        (∃ (p : PlacePt K) (v : FinPlace ℚ),
          p.rational = v ∧ v.p.val ≠ 5 ∧ w ∈ p.D) →
        ∃ e, (∀ i, C.α g y i = a e i * C.α g x i) ∧
          (∀ i, (C.β hr g y.2 i).val =
            reduceTint N (a e i) * (C.β hr g x.2 i).val) := by
  let P (z : ℂ) (a : Fin S.n → GaussianInt) :=
    ∀ i, (a i : ℂ) = exp (C.d*t) * z ^ C.orient i
  let A (a : Fin S.n → GaussianInt) :=
    ∀ i, ‖(a i : ℂ)‖ ≤ exp L ∧ IsUnit (reduceTint N (a i))
  have hA : ∃ a, A a := ⟨fun _ => 1, fun _ => by simp [Real.one_le_exp hL]⟩
  obtain ⟨a, ha, hb⟩ := Canvas.branches S.H S.index S.M.c.toMonoidHom h A hA P
    (fun _ _ h _ h' => funext fun i => GaussianInt.toComplex_injective ((h i).trans (h' i).symm))
  refine ⟨a, ha, ?_⟩
  rintro x y w he hx hy rfl hc hbnd ⟨p, v, hp, h5, hw⟩
  let z : S.H := ⟨_, C.shift_mem he hx hy⟩
  choose b hα hβ using fun i =>
    digit_calibrate hr hS.admits p v hp h5 w.1 ht z hw C.d _ (C.oriented i)
  have hb' : A b := by
    intro i
    rw [hα, norm_mul, norm_zpow, S.M.norm, one_zpow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), hβ]
    exact ⟨hbnd, Units.isUnit _⟩
  obtain ⟨e, rfl⟩ := hb z hc b hb' hα
  refine ⟨e, fun i => ?_, fun i => ?_⟩
  · rw [hα i]; exact C.shift_α he hx hy i
  · rw [C.shift_β hr he hx hy i, Units.val_mul, hβ i]

variable [PeriodRings]

lemma β_read (hr : N ∣ 5^k) (g : K) (B : S.M.Book C.d) (inv : Bool) :
    ∃ bit : Bool, ∀ i : Fin S.n, ∃ f : Matrix B.Ix B.Ix (ZMod (5^k)) →+ Tint N,
      ∀ x : K, g⁻¹*x ∈ S.H →
        f (B.rep.red k (GalCompact.gal K (if inv then x⁻¹ else x))) =
          (if bit then (C.β hr g x i)⁻¹ else C.β hr g x i).val := by
  cases inv
  · refine ⟨decide (C.pos = .low), fun i => ?_⟩
    obtain ⟨f, hf⟩ := digit_read hr B g⁻¹ 1 _ (C.oriented i)
    refine ⟨f, fun x hx => ?_⟩
    have he : g⁻¹*x*1 ∈ S.H := by rwa [mul_one]
    have hp : (⟨_, he⟩ : S.H) = S.path g x := Subtype.ext (by rw [S.path_val hx]; simp)
    change f (B.rep.red k (GalCompact.gal K x)) = _
    rw [hf x he, hp]
    by_cases h : C.pos = .low <;> simp [β, h]
  · refine ⟨decide (¬ C.pos = .low), fun i => ?_⟩
    obtain ⟨f, hf⟩ := digit_read hr B 1 g _ (C.oriented i)
    refine ⟨f, fun x hx => ?_⟩
    have he : 1*x⁻¹*g ∈ S.H := by simpa using S.H.inv_mem hx
    have hp : (⟨_, he⟩ : S.H) = (S.path g x)⁻¹ := Subtype.ext (by simp [S.path_val hx])
    rw [ite_eq_left rfl, hf _ he, hp, map_inv]
    by_cases h : C.pos = .low <;> simp [β, h]

lemma β_eq (hr : N ∣ 5^k) (g : K) (B : S.M.Book C.d)
    {x y : K} (hx : g⁻¹*x ∈ S.H) (hy : g⁻¹*y ∈ S.H)
    (h : B.rep.red k (GalCompact.gal K x) = B.rep.red k (GalCompact.gal K y)) :
    C.β hr g x = C.β hr g y := by
  obtain ⟨b, hb⟩ := C.β_read hr g B false
  funext i
  obtain ⟨f, hf⟩ := hb i
  have e := Units.ext ((hf x hx).symm.trans ((congrArg f h).trans (hf y hy)))
  cases b <;> simpa using e

end Score
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
