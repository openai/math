module

public import OAI.NumberTheory.RankCircuits.Config.Basic

/-! # Interior syntax -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero

open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


def Strict (x : Config S K α) : Prop := ∀ z ∈ x.sensors, 0 < z.size

def Interior (x : Config S K α) : Prop := x.Sep ∧ Strict x

variable {x y : Config S K α}

lemma Strict.good (h : Strict x) : x.Good := fun z hz => (h z hz).le

lemma Interior.valid (h : Interior x) : x.Valid := ⟨h.1,h.2.good⟩

@[simp] lemma strict_zero : Strict (0 : Config S K α) := by simp [Strict]

@[simp] lemma strict_add : Strict (x+y) ↔ Strict x ∧ Strict y := by
  simp [Strict,or_imp,forall_and]

@[simp] lemma strict_record (p : S.Site) {B : Type*} (f : α → B) :
    Strict (record (K:=K) p f) := by simp [Strict]

@[simp] lemma strict_sensor (z : Sensor K α) :
    Strict (sensor (S:=S) z) ↔ 0 < z.size := by simp [Strict]

@[simp] lemma strict_pull (g : β → α) : Strict (pull g x) ↔ Strict x := by
  simp [Strict,pull]

lemma Interior.add (hx : Interior x) (hy : Strict y) : Interior (x+y) :=
  ⟨hx.1.add,strict_add.mpr ⟨hx.2,hy⟩⟩

lemma Interior.record (hx : Interior x) {p : S.Site} {B : Type*} {f : α → B} :
    Interior (x + record p f) :=
  hx.add (strict_record _ _)

lemma Interior.pull (hx : Interior x) {g : β → α} (hg : Function.Injective g) :
    Interior (pull g x) :=
  ⟨(hx.valid.pull hg).sep,(strict_pull g).mpr hx.2⟩


lemma Interior.prod {y : Config S K β} (hx : Interior x) (hy : Interior y) :
    Interior (x.prod y) :=
  ⟨(hx.valid.prod hy.valid).sep,by simp [Config.prod,hx.2,hy.2]⟩

lemma Interior.scale (hx : Interior x) {t} (ht : 0 < t) :
    Interior (scale t x) := by
  refine ⟨(hx.valid.scale ht.le).sep,?_⟩
  simp [Strict,Config.scale]
  exact fun z hz => mul_pos ht (hx.2 z (by simpa using hz))

lemma Interior.move {p q : S.Site} {B : Type*} {f : α → B}
    (h : Interior (x + Config.record p f)) :
    Interior (x + Config.record q f) :=
  ⟨((valid_move_record _).mp h.valid).sep,by simpa using h.2⟩

variable {t : ℝ} {z : Config S K α}

lemma strict_mix (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : Strict x) (hy : Strict y) : Strict z := by
  induction h with
  | refl => exact hx
  | record => simp
  | mask =>
    simp only [mask,strict_sensor] at *
    rcases ht.1.eq_or_lt with e|e
    · simpa [← e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos e hy)
  | add _ _ ix iy =>
    rw [strict_add] at hx hy ⊢
    exact ⟨ix hx.1 hy.1,iy hx.2 hy.2⟩

lemma interior_mix (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : Interior x) (hy : Interior y) : Interior z :=
  ⟨(h.valid ht hx.valid hy.valid).sep,strict_mix h ht hx.2 hy.2⟩


def inflate (r : ℝ) (z : Sensor K α) : Sensor K α :=
  {z with center := z.center - r, size := z.size + r}

/-- Grow sensors holding plus fixed. -/
def swell (r : ℝ) : Config S K α →+ Config S K α := Config.map id (inflate r)

@[simp] lemma inflate_plus (r) (z : Sensor K α) : (inflate r z).plus = z.plus := by
  unfold Sensor.plus; dsimp [inflate]; ring

@[simp] lemma records_swell (r) : (swell r x).records = x.records := by simp [swell]

@[simp] lemma sensors_swell (r) : (swell r x).sensors = x.sensors.map (inflate r) := rfl

@[simp] lemma swell_record (r) (p : S.Site) {B : Type*} (f : α → B) :
    swell r (record (K:=K) p f) = record p f := by ext1 <;> simp

lemma swell_sensor (r) (z : Sensor K α) :
    swell r (sensor (S:=S) z) = sensor (inflate r z) := by ext1 <;> simp

@[simp] lemma swell_mask (r) (b : Band) (f : α → 𝓞 K) (c s) :
    swell r (mask (S:=S) b f c s) = mask b f (c-r) (s+r) := swell_sensor ..

@[simp] lemma sep_swell (r) : (swell r x).Sep ↔ x.Sep := by simp [Config.Sep]

@[simp] lemma holds_swell (r) (p : S.Site) {B : Type*} (f : α → B) :
    (swell r x).Holds p f ↔ x.Holds p f := by simp [Holds]

@[simp] lemma swell_zero : swell 0 x = x := by induction x using Config.induction_on <;> simp [*]

lemma swell_pull (r) (g : β → α) : swell r (pull g x) = pull g (swell r x) := by
  induction x using Config.induction_on <;> simp [*]


lemma swell_prod (r) (y : Config S K β) :
    swell r (x.prod y) = (swell r x).prod (swell r y) := by simp [Config.prod,swell_pull]

lemma scale_swell (r a) : scale a (swell r x) = swell (a*r) (scale a x) := by
  induction x using Config.induction_on <;> simp [*,mul_sub,mul_add]

lemma swell_mix (h : Mix t x y z) (a b) :
    Mix t (swell a x) (swell b y) (swell ((1-t)*a+t*b) z) := by
  have md (c s c' s') (r : Band) (f : α → 𝓞 K) :
      Mix t (swell a (mask (S:=S) r f c s)) (swell b (mask r f c' s'))
        (swell ((1-t)*a+t*b) (mask r f ((1-t)*c+t*c') ((1-t)*s+t*s'))) := by
    rw [swell_mask,swell_mask,swell_mask]
    convert Mix.mask using 2 <;> ring
  induction h with
  | add _ _ i j => simpa using i.add j
  | record f h => simp only [swell_record]; exact Mix.record _ h
  | mask => exact md ..
  | refl x =>
    induction x using Config.induction_on with
    | add _ _ i j => simpa using i.add j
    | mask r f c s =>
      simpa [← add_mul] using md c s c s r f
    | _ => simp; exact Mix.refl _


lemma swell_mix' (h : Mix t x y z) (a) :
    Mix t (swell a x) (swell a y) (swell a z) := by
  simpa [← add_mul] using swell_mix h a a

lemma swell_strict (hx : x.Good) {r} (hr : 0 < r) : Strict (swell r x) := by
  simp [Strict,inflate]
  exact fun z hz => add_pos_of_nonneg_of_pos (hx z hz) hr

lemma swell_interior (hx : x.Valid) {r} (hr : 0 < r) : Interior (swell r x) :=
  ⟨(sep_swell r).mpr hx.sep,swell_strict hx.good hr⟩

lemma Interior.nhds (hx : Interior x) : ∀ᶠ r in 𝓝 0, Interior (swell r x) := by
  simp [Interior,hx.1,Strict,inflate]
  simp_rw [← Multiset.mem_toFinset]
  rw [eventually_all_finset]
  intro z hz
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr (hx.2 z (by simpa using hz)))] with r hr
  exact neg_lt_iff_pos_add'.mp hr
