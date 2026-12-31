module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup.Backdrop
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.SlateGlass
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Geometry of the mixed prism
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

namespace Setup
open Lab EN Real Compression Bays

variable {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {s : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c} {t : Tuner} {G : Geo K}

variable {q : Setup A t h s}

def temp (q : Setup A t h s) (G : Geo K) (z : q.R.Temp) : q.Voices G :=
  fun j => anchor G _ (z j)

def salary (q : Setup A t h s) (G : Geo K) : q.R.Temp →ₗ[ℝ] ℝ where
  toFun z := ∑ j, q.R.wt q.m j.1 * (z j * q.cal G j)
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply,add_mul,mul_add]
  map_smul' a z := by simp only [Pi.smul_apply,smul_eq_mul, RingHom.id_apply,
    mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_left_comm ..

lemma store_dist (x y : q.Voices G) :
    dist (pool (store x)) (pool (store y)) ^ 2 = ∑ j, dist (x j) (y j)^2 := by
  simp only [pool_dist,store,dist_tensPi]
  exact Fintype.sum_fiberwise _ (fun j => dist (x j) (y j)^2)

namespace Backdrop

variable {c : q.Circuit} (d : Backdrop G c) (e : q.Circuit)

def view (z : q.R.Temp) := d.all (before c (before e (send (q.temp G z))))

lemma view_zero : d.view e 0 = 0 := by
  unfold view
  rw [← d.zero]
  congr 1
  have ht : q.temp G 0 = 0 := funext fun j => anchor_zero ..
  rw [ht,send_zero]
  ext b
  simp [before]

lemma view_dist (z w : q.R.Temp) :
    dist (d.view e z) (d.view e w) ^ 2 =
      ∑ j, (z j - w j)^2 * rate G (q.letter j) := by
  simp only [view,d.dist_sq,before,dist_push]
  rw [← d.dist_sq,d.direct,d.direct,store_dist]
  simp only [temp,dist_anchor,mul_pow,sq_abs,sq_sqrt (rate_nonneg ..)]

lemma view_size (z : q.R.Temp) :
    dist 0 (d.view e z) ^ 2 = ∑ j, (z j)^2 * rate G (q.letter j) := by
  rw [dist_comm, ← d.view_zero e,view_dist]
  simp

/-- Thermal prism. -/
def glass : Glass G q.work q.R where
  z := d.view e
  salary := q.salary G
  zero := d.view_zero e
  shift y v := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_comm,view_dist,view_size]
    simp
  scale t y := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow,sq_abs,view_size,view_size]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum,mul_assoc]

lemma views_tied {B : q.R.Brush} (h : ∀ b, Mixer.Routed (B b) (e b)) (z)
    (tie : ∀ b, Wedge.Ties (B b) (fun j => z ⟨b,j⟩)) :
    d.view e z = pool (fun i => push (d.pick i) (store (q.temp G z) i)) := by
  have eq : before e (send (q.temp G z)) = send (q.temp G z) :=
    funext fun b => Wedge.fixed (G:=q.geo G b) (h b) _ (tie b)
  rw [view,eq,d.via]

/-- Bank thermometer beams for this slate before the first brush. -/
def note (z : q.R.Temp) (i : q.Index) : Echo G (q.bank i) where
  point t := push (d.pick i) (store (q.temp G (t • z)) i)
  variance := ∑ j : q.g.Part i, z j ^ 2 * rate G (q.letter j)
  start := by
    rw [zero_smul,show q.temp G 0 = 0 from funext fun j => anchor_zero ..,
        store_zero, Pi.zero_apply,push_zero]
  ray {s t} _ _ := by
    simp only [dist_push,store,temp,dist_tensPi,dist_anchor,mul_pow,sq_abs,
      sq_sqrt (rate_nonneg ..),Pi.smul_apply,smul_eq_mul, ← sub_mul]
    rw [Finset.mul_sum]
    simp only [mul_assoc]

lemma note_zero {z : q.R.Temp} {i : q.Index} (hi : ∀ j : q.g.Part i, z j = 0) :
    d.note z i = 0 := by
  apply echo_ext
  intro t
  simp only [note,temp,store,Pi.smul_apply,hi,smul_zero,anchor_zero,tensPi_zero,push_zero]
  rfl

lemma point_only (z : q.R.Temp) (i : q.Index) (w : ℝ) :
    (d.note (q.g.only i z) i).point w = (d.note z i).point w := by
  simp only [note,temp,store,Pi.smul_apply,Reel.Groups.only]
  congr 2
  ext j
  rw [ite_eq_left j.prop]

end Backdrop

structure Screen (q : Setup A t h s) (Q : Choir A G p) : Prop where
  pre : Preflight h t s
  fits : q.Fits
  valid : Q.Valid

namespace Screen

variable [GenericKit.{0}] [VelocityKit.{0}]
  {Q : Choir A G p} (hs : q.Screen Q)
include hs

lemma strong : q.band.Strong q.m (cap s) (body s) q.g :=
  hs.pre.toWarmup.strong hs.fits

lemma slot_rate (j) :
    rate G (q.letter j) = q.R.rate j.1 * log (Nat.card (q.band.label j)) :=
  (hs.valid.good (q.R.rate j.1)).rate _

lemma slot_small (j) : log (Nat.card (q.band.label j)) ≤ cap s :=
  ((hs.pre.ripe (q.R.summand j.1)).1).trans (by growth unfold [cap,pot] [hs.pre.big])

lemma sum_wt {p : q.R.Slot → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hp : ∀ j, p j ≤ q.R.wt q.m j.1 * u) :
    (∑ j, p j) ≤ cap s * u := by
  refine (Finset.sum_le_sum fun j _ => hp j).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hs.fits.size.total hu

variable {a : Arcade q.m (cap s)}

lemma temp_small {z : q.R.Temp} (hz : a.Temps z) :
    q.tempSq z ≤ (a.u*cap s ^ 10)^2 := by
  refine (hs.sum_wt (u:=a.u^2*cap s ^ 13) (by positivity) ?_).trans ?_
  · intro j
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left (hs.slot_small j) (sq_nonneg _)).trans (by
      growth [show 0 ≤ z j from hz.1 j,hz.2 j,a.riches,a.pos])
  · growth [a.riches,a.pos]

variable {g : q.Circuit} (d : Backdrop G g) (e : q.Circuit)

lemma temp_sq (z) : workerClock q.m * dist 0 (d.view e z) ^ 2 = q.tempSq z := by
  rw [Backdrop.view_size,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hs.slot_rate,Reel.wt_eq]; ring

lemma cool (a : Arcade q.m (cap s)) : (d.glass e).Cool a := by
  intro z hz
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity)]
  exact (hs.temp_sq d e z).trans_le (hs.temp_small hz)

end Screen
end Setup
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
