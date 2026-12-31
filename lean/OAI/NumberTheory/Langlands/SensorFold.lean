module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Calibrated
public import OAI.NumberTheory.Langlands.EN.Shift
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
public import OAI.NumberTheory.Langlands.SensorScript
import OAI.NumberTheory.Langlands.Bose.Bridge
import OAI.NumberTheory.Langlands.Tensor.BlendOps

/-!
# Folded pairs for scalar transfer

Data of a bend in the sense of W3, and the PL prescription for
the folded pair of sensors. Parameter `t` measure outwards from
the midpoint; `t=1` at the endpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

lemma Bose.Band.thin {a b : ℝ} {f g : ℂ → ℝ} (hf : Band a b f)
    (h : IsPL g) (bounds : ∀ v, 0 ≤ g v ∧ g v ≤ f v) : Band a b g :=
  ⟨hf.pos, h, fun v => (bounds v).1,
    fun v hv => hf.mem v (hv.trans_le (bounds v).2)⟩

namespace WeightMonodromy.Thread

open Bose EN

variable {K : Type} [NormedField K]

structure Fold (T : Thermal K) (X : Lab finiteKit) (A : ALab finiteKit) where
  cal : T.Calibrated
  u : X.Map A.lab
  q : ℕ
  r : ℕ
  y : T.Tag → X → K
  z : T.Tag → A → K
  hy : T.Slot q y
  hz : T.Slot r z
  k : ℝ
  c : K
  hk : 0 ≤ k
  hc : ‖c‖ = Real.exp (-k)
  d : ℝ
  carry : ∀ i x a, ‖z i (a+u x) - z i a - c * y i x‖ ≤ Real.exp (-d)
  f : ℂ → ℝ
  a : ℝ
  fq : Band a (q*a) f
  fr : Band a (r*a) f
  hd : ∀ v, f v ≤ d

namespace Fold

variable {T : Thermal K} {X : Lab finiteKit} {A : ALab finiteKit}
  (F : Fold T X A)

def gate := shear A F.u

def half : ℂ → ℝ := fun v => max (F.f v - F.k) 0 / 2

def lo (t : ℝ) : ℂ → ℝ := fun v => (1 - t) * F.half v

def hi (t : ℝ) : ℂ → ℝ := fun v => F.f v - F.lo t v

lemma lo_pl (t : ℝ) : IsPL (F.lo t) :=
  (((F.fr.pl.sub (.const _)).max (.const _)).div_const _).const_mul _

lemma hi_pl (t : ℝ) : IsPL (F.hi t) :=
  F.fr.pl.sub (F.lo_pl t)

lemma half_nn (v : ℂ) : 0 ≤ F.half v := div_nonneg (le_max_right ..) (by norm_num)

lemma half_le (v : ℂ) : F.half v ≤ F.f v / 2 :=
  div_le_div_of_nonneg_right (max_le (sub_le_self _ F.hk) (F.fr.nonneg v)) (by norm_num)

lemma hi_mono {s t : ℝ} (h : s ≤ t) (v : ℂ) : F.hi s v ≤ F.hi t v :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) (F.half_nn v)) _

lemma hi_mid (t : ℝ) (v : ℂ) : F.hi 0 v = (F.hi t v + F.hi (-t) v) / 2 := by
  rw [hi, hi, hi, lo, lo, lo]
  ring

variable {t : ℝ}

lemma lo_nn (ht : t ≤ 1) (v : ℂ) : 0 ≤ F.lo t v :=
  mul_nonneg (by linarith) (F.half_nn v)

lemma lo_le (ht : -1 ≤ t) (v : ℂ) : F.lo t v ≤ F.f v := by
  calc
    _ ≤ 2 * F.half v := mul_le_mul_of_nonneg_right (by linarith) (F.half_nn v)
    _ ≤ F.f v := by linarith [F.half_le v]

lemma hi_le (ht : t ≤ 1) (v : ℂ) : F.hi t v ≤ F.f v :=
  sub_le_self _ (F.lo_nn ht v)

/-- Key exposure identity for replacing a weaker reading. -/
lemma replace (ht : t ≤ 1) (v : ℂ) :
    F.lo t v = max (F.hi (-t) v - F.k) 0 := by
  have eq : F.hi (-t) v = F.f v - 2 * F.half v + F.lo t v := by
    rw [hi, lo, lo]
    ring
  rcases le_total (F.f v) F.k with h|h
  · have hz : F.half v = 0 := by simp [half, h]
    have lz : F.lo t v = 0 := by simp [lo,hz]
    rw [eq, lz, hz, max_eq_right]
    linarith
  · have e : F.half v = (F.f v - F.k)/2 := by simp [half, h]
    rw [show F.hi (-t) v - F.k = F.lo t v by linarith, max_eq_left (F.lo_nn ht v)]

lemma lo_band (ht : |t| ≤ 1) : Band F.a (F.q*F.a) (F.lo t) :=
  let ⟨l,h⟩ := abs_le.mp ht
  F.fq.thin (F.lo_pl t) fun v => ⟨F.lo_nn h v, F.lo_le l v⟩

lemma hi_band (ht : |t| ≤ 1) : Band F.a (F.r*F.a) (F.hi t) :=
  let ⟨l,h⟩ := abs_le.mp ht
  F.fr.thin (F.hi_pl t) fun v => ⟨sub_nonneg.mpr (F.lo_le l v), F.hi_le h v⟩

@[simp] lemma lo_one : F.lo 1 = 0 := by ext; simp [lo]
@[simp] lemma hi_one : F.hi 1 = F.f := by ext; simp [hi]
@[simp] lemma lo_zero : F.lo 0 = F.half := by ext; simp [lo]
@[simp] lemma hi_zero : F.hi 0 = F.f - F.half := by ext; simp [hi]

/-- The split panel (before applying the shear). -/
def split (B : Body) (t : ℝ) : Panel T (X.prod A.lab) :=
  (T.sensorOne X B (F.lo t) F.y).prod (T.sensorOne A.lab B (F.hi t) F.z)

lemma fund [BetaAPI] (B : Body) (ht : |t| ≤ 1) :
    (F.split B t).fund =
      (B.width * (logCard X + logCard A.lab) + amount F.f)/2 := by
  have e : amount (F.lo t) + amount (F.hi t) = amount F.f := by
    rw [amount, amount, amount, ← MeasureTheory.integral_add
      (F.lo_band ht).integrable (F.hi_band ht).integrable]
    simp [hi]
  dsimp only [split, Panel.prod]
  rw [Thermal.sensorOne_fund, Thermal.sensorOne_fund, ← e]
  ring

end Fold
end WeightMonodromy.Thread
end OAI.NumberTheory.Langlands
end
end

/-!
# Unsplit reading rule across the fold

For t nonnegative, while reading the second coordinate with excess
`hi t`, reading the first with excess `lo t` is equivalent to reading
the **sheared** second coordinate with excess `hi (-t)`. Likewise
symmetrically. This is the arithmetic core of the scalar bend argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Fold

open Bose

variable {K : Type} [NormedField K]
variable {T : Thermal K} {X : Lab finiteKit} {A : ALab finiteKit}
  (F : Fold T X A)
  (B : Body)
  {i : Index} {w : T.Sample i}

def Y (i : Index) (w : T.Sample i) : X.prod A.lab → K :=
  F.y (T.tag i w) ∘ Prod.fst

def Z (i : Index) (w : T.Sample i) : X.prod A.lab → K :=
  F.z (T.tag i w) ∘ Prod.snd

def demand (t : ℝ) (d : T.Desk i w (X.prod A.lab)) : Prop :=
  d.Has B id ∧
  d.Can (fun v => B v + F.hi t v) (F.Z i w) ∧
  d.Can (fun v => B v + F.hi (-t) v) (F.Z i w ∘ F.gate)

variable {d : T.Desk i w (X.prod A.lab)} {t : ℝ}

/-- The low read is equivalent to reading the difference. -/
private lemma switch (h : d.Has B id) (ht : |t| ≤ 1) :
    d.Can (fun v => B v + F.lo t v) (F.Y i w) ↔
    d.Can (fun v => B v + F.hi (-t) v) (F.Z i w ∘ F.gate - F.Z i w) := by
  have he : -t ≤ 1 := (neg_le_abs t).trans ht
  have rep := F.replace ((le_abs_self t).trans ht)
  have pl := B.isPL.add (F.hi_pl (-t))
  have err := h.bonus (y := (F.Z i w ∘ F.gate - F.Z i w) - F.c • F.Y i w)
    (fun l => F.cal.charge_le (F.carry _ _ _) i w)
  rw [← (err.mono pl (fun v => add_le_add le_rfl ((F.hi_le he v).trans (F.hd v)))).translate]
  constructor
  · intro r
    refine (r.scale F.c F.k (F.cal.charge_le F.hc.le i w)).mono pl (fun v => ?_)
    linarith [rep v, le_max_left (F.hi (-t) v - F.k) 0]
  · intro r
    have c0 : F.c ≠ 0 := norm_ne_zero_iff.mp (by rw [F.hc]; positivity)
    have ci : ‖F.c⁻¹‖ = Real.exp (- -F.k) := by rw [norm_inv, F.hc, ← Real.exp_neg]
    have base : d.Can B (F.Y i w) :=
      h.can _ (fun l => (F.hy i w).abs_le () _)
    have rr := r.scale F.c⁻¹ (-F.k) (F.cal.charge_le ci.le i w)
    rw [inv_smul_smul₀ c0] at rr
    refine (rr.max base).mono (B.isPL.add (F.lo_pl t)) fun v => ?_
    rw [rep v, add_max, add_zero, ← add_sub_assoc]
    exact le_rfl

private lemma weak (h : 0 ≤ t) {y : X.prod A.lab → K}
    (r : d.Can (fun v => B v + F.hi t v) y) :
    d.Can (fun v => B v + F.hi (-t) v) y :=
  r.mono (B.isPL.add (F.hi_pl _)) (fun v => add_le_add le_rfl (F.hi_mono (by linarith) v))

variable [ChordAPI] (i) (w : T.Sample i) (ht : |t| ≤ 1) (ht0 : 0 ≤ t)
include ht

private lemma splitAt (e : (X.prod A.lab).Gate (X.prod A.lab))
    (he : Prod.fst ∘ e = Prod.fst) :
    Presents (((F.split B t).gate e.symm).draw i.b (T.tag i w))
      (fun d : T.Desk i w (X.prod A.lab) =>
        d.Has B id ∧
        d.Can (fun v => B v + F.hi (-t) v) (F.Z i w ∘ F.gate - F.Z i w) ∧
        d.Can (fun v => B v + F.hi t v) (F.Z i w ∘ e)) := by
  refine (((Script.sensorOne i w F.hy B (F.lo_band ht)).prod
    (Script.sensorOne i w F.hz B (F.hi_band ht))).gate e.symm).presents.congr ?_
  intro d
  change (d.Has B (Prod.fst ∘ e) ∧ d.Can _ (F.y _ ∘ Prod.fst ∘ e)) ∧
    (d.Has B (Prod.snd ∘ e) ∧ d.Can _ (F.Z i w ∘ e)) ↔ _
  constructor
  · rintro ⟨⟨a,b⟩,c,k⟩
    have h := (a.pair c).full e.injective
    rw [he] at b
    exact ⟨h, (F.switch B h ht).1 b, k⟩
  · rintro ⟨h,v,k⟩
    rw [he]
    exact ⟨⟨h.comp Prod.fst, (F.switch B h ht).2 v⟩, h.comp (Prod.snd ∘ e), k⟩

include ht0

lemma split_pos :
    Presents ((F.split B t).draw i.b (T.tag i w)) (F.demand (w := w) B t) := by
  rw [← Tensor.Sheet.map_id ((F.split B t).draw ..)]
  refine (F.splitAt B i w ht (.refl _) rfl).congr fun d => ?_
  change _ ∧ _ ∧ d.Can _ (F.Z i w) ↔ _
  constructor
  · rintro ⟨h,k,r⟩
    exact ⟨h,r,by simpa using k.add (F.weak B ht0 r)⟩
  · rintro ⟨h,r,s⟩
    exact ⟨h, s.sub (F.weak B ht0 r), r⟩

lemma split_neg :
    Presents (((F.split B t).gate F.gate.symm).draw i.b (T.tag i w))
      (F.demand (w := w) B (-t)) := by
  refine (F.splitAt B i w ht F.gate rfl).congr fun d => ?_
  rw [demand, neg_neg]
  constructor
  · rintro ⟨h,k,s⟩
    exact ⟨h,by simpa using (F.weak B ht0 s).sub k,s⟩
  · rintro ⟨h,r,s⟩
    exact ⟨h, (F.weak B ht0 s).sub r, s⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Fold
end
end

/-!
# The fold has an affine presentation

Upgrade over fixed taps, via two simultaneous lens chords for
the two requirements of the unsplit demand.
-/

public section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor Analysis.Langlands.Square Filter Topology

lemma Band.make_upgrade {f : ℂ → ℝ} {a b} (hf : Band a b f) (B : Body) :
    let F := fun z : Space => B z.snd + f z.snd
    let U := fun z : Space => B z.snd
    IsPL F ∧ U ≤ F ∧ U =ᶠ[𝓝 0] F := by
  refine ⟨(B.isPL.add hf.pl).overPlane, fun z => le_add_of_nonneg_right (hf.nonneg _), ?_⟩
  have hc : Continuous (fun z : Space => D z.snd) := by fun_prop
  have low : D (0:Space).snd < a := by simpa using hf.pos
  filter_upwards [hc.continuousAt (gt_mem_nhds low)] with z hz
  rcases (hf.nonneg z.snd).eq_or_lt with h | h
  · rw [←h, add_zero]
  · exact False.elim ((hf.mem _ h).1.not_gt hz)

lemma Band.chord [ChordAPI] {f g m : ℂ → ℝ} {a b} (hf : Band a b f) (hg : Band a b g)
    (hm : ∀ v, m v = (f v + g v) / 2) (B : Body) :
    let goal := fun (x : Lens Space) (h : ℂ → ℝ) =>
      x.Upgrade (fun z => B z.snd) (fun z => B z.snd + h z.snd)
    ∃ x y z, goal x f ∧ goal y g ∧ goal z m ∧
      ∀ k {A} [CommRing A] (r : A),
        Sheet.Blend (1/2) (1/2) (x.sheet k r) (y.sheet k r) (z.sheet k r) := by
  obtain ⟨p,q,r⟩ := hf.make_upgrade B
  obtain ⟨s,t,u⟩ := hg.make_upgrade B
  obtain ⟨x,y,hx,hy,h⟩ := ChordAPI.chord p s q t r u
  have half : 0 ≤ (1/2 : ℝ) := by norm_num
  obtain ⟨z,hz,hb⟩ := h half half (by norm_num)
  refine ⟨x,y,z,hx,hy,?_,hb⟩
  convert hz using 1
  · ext; ring
  · ext; rw [hm]; ring

end OAI.NumberTheory.Langlands.Bose

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Fold

open Bose Tensor

variable {K : Type} [NormedField K]
variable {T : Thermal K} {X : Lab finiteKit} {A : ALab finiteKit}
  (F : Fold T X A)
  (B : Body) (i : Index) (w : T.Sample i)

private lemma install {l r : Lens Space} {t : ℝ}
    (hl : l.Upgrade (fun z => B z.snd) (fun z => B z.snd + F.hi t z.snd))
    (hr : r.Upgrade (fun z => B z.snd) (fun z => B z.snd + F.hi (-t) z.snd)) :
    Presents (labels B.base id * l.sheet i.b (F.Z i w) * r.sheet i.b (F.Z i w ∘ F.gate))
      (F.demand (w := w) B t) :=
  (((Presents.taps B id).upgrade hl
    (fun _ h => h.can (F.Z i w) (fun _ => (F.hz i w).abs_le () _))).upgrade hr
    (fun _ h => h.1.can (F.Z i w ∘ F.gate) (fun _ => (F.hz i w).abs_le () _))).congr
    (fun _ => and_assoc)

lemma blend [ChordAPI] {t : ℝ} (ht : |t| ≤ 1) :
    ∃ x y z,
      Presents x (F.demand (w := w) B t) ∧
      Presents y (F.demand (w := w) B (-t)) ∧
      Presents z (F.demand (w := w) B 0) ∧
      Sheet.Blend (1/2) (1/2) x y z := by
  have ht' : |(-t)| ≤ 1 := by rwa [abs_neg]
  obtain ⟨_,_,_,a,b,c,h⟩ :=
    (F.hi_band ht).chord (F.hi_band ht') (F.hi_mid t) B
  obtain ⟨_,_,_,a',b',c',h'⟩ :=
    (F.hi_band ht').chord (F.hi_band (t := - -t) (by simpa using ht)) (F.hi_mid (-t)) B
  refine ⟨_,_,_, F.install B i w a a', F.install B i w b b', F.install B i w c ?_,
    ((Sheet.Blend.refl (by norm_num) _).mul (h _ _)).mul (h' _ _)⟩
  rw [neg_zero]
  exact c'

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Fold
