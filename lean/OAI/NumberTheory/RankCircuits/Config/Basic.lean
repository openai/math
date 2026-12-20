module

public import OAI.NumberTheory.RankCircuits.Config.Syntax

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

open NumberField

variable {S : Scene} {K α β γ : Type} [Field K]
variable {x y : Config S K α} {B C : Type*} {f : α → B} {p : S.Site}
variable {I : Type*}

@[simp] theorem records_record :
    (record (K := K) p f).records = {⟨p, Setoid.ker f⟩} := rfl
@[simp] theorem sensors_record : (record (K := K) p f).sensors = 0 := rfl
@[simp] theorem records_sensor (z : Sensor K α) : (sensor (S := S) z).records = 0 := rfl
@[simp] theorem sensors_sensor (z : Sensor K α) : (sensor (S := S) z).sensors = {z} := rfl

@[simp] theorem records_map (r z) :
    (map (β := β) r z x).records = x.records.map r := rfl
@[simp] theorem sensors_map (r z) :
    (map (β := β) r z x).sensors = x.sensors.map z := rfl

@[simp] theorem records_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).records = ∑ i ∈ s, (w i).records :=
  map_sum (⟨⟨records,rfl⟩,fun _ _ => rfl⟩ : Config S K α →+ _) _ _

@[simp] theorem sensors_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).sensors = ∑ i ∈ s, (w i).sensors :=
  map_sum (⟨⟨sensors,rfl⟩,fun _ _ => rfl⟩ : Config S K α →+ _) _ _

theorem record_congr (g : α → C) (h : ∀ a b, f a = f b ↔ g a = g b) :
    record (K := K) p f = record p g := by
  simpa [record] using (Setoid.ext h : Setoid.ker f = Setoid.ker g)

@[elab_as_elim] theorem induction_on {P : Config S K α → Prop}
    (x : Config S K α) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (record : ∀ p {B : Type} (f : α → B), P (record p f))
    (mask : ∀ b f c s, P (mask b f c s)) : P x := by
  obtain ⟨rs,ss⟩ := x
  induction rs using Multiset.induction_on with
  | empty =>
    induction ss using Multiset.induction_on with
    | empty => exact zero
    | cons z ss ih =>
      convert add _ _ (mask z.band z.read z.center z.size) ih using 2
      all_goals simp [Config.mask]
  | cons r rs ih =>
    convert add _ _ (record r.site (Quotient.mk r.eqv)) ih using 2
    all_goals simp


@[simp] theorem good_zero : (0 : Config S K α).Good := by simp [Good]

@[simp] theorem good_add : (x+y).Good ↔ x.Good ∧ y.Good := by
  simp [Good, or_imp, forall_and]

theorem Good.add (hx : x.Good) (hy : y.Good) : (x+y).Good :=
  good_add.mpr ⟨hx,hy⟩

@[simp] theorem good_record : (record (K := K) p f).Good := by simp [Good]

@[simp] theorem good_sensor {z : Sensor K α} :
    (sensor (S := S) z).Good ↔ 0 ≤ z.size := by simp [Good]

@[simp] theorem good_mask {b} {f : α → 𝓞 K} {c s} :
    (mask (S := S) b f c s).Good ↔ 0 ≤ s := good_sensor

@[simp] theorem good_sum (s : Finset I) (w : I → Config S K α) :
    (∑ i ∈ s, w i).Good ↔ ∀ i ∈ s, (w i).Good := by
  classical
  induction s using Finset.induction_on <;> simp [*]

/-- All records agree. -/
def Same (x : Config S K α) (a b : α) : Prop :=
  ∀ r ∈ x.records, r.eqv.r a b

variable {a b : α}

@[simp] theorem same_add : (x+y).Same a b ↔ x.Same a b ∧ y.Same a b := by
  simp [Same, or_imp, forall_and]

@[simp] theorem same_record : (record (K := K) p f).Same a b ↔ f a = f b := by
  simp [Same]

@[simp] theorem same_sensor {z : Sensor K α} :
    (sensor (S := S) z).Same a b := by simp [Same]

theorem sep_iff : x.Sep ↔ ∀ a b, x.Same a b → a = b := .rfl

theorem Sep.add (hx : x.Sep) : (x+y).Sep :=
  fun _ _ h => hx (same_add.mp h).1

theorem valid_zero [Subsingleton α] : (0 : Config S K α).Valid :=
  ⟨fun _ _ _ => Subsingleton.elim .., good_zero⟩

theorem Valid.add (hx : x.Valid) (hy : y.Good) : (x+y).Valid :=
  ⟨hx.sep.add,hx.good.add hy⟩

theorem Valid.record (hx : x.Valid) : (x + record p f).Valid :=
  hx.add good_record

@[simp] theorem valid_record_iff :
    (record (K := K) p f).Valid ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    exact h.sep (same_record.mpr hab)
  · exact fun h => ⟨fun _ _ hab => h (same_record.mp hab), good_record⟩

theorem valid_id : (record (K := K) p (@id α)).Valid :=
  valid_record_iff.mpr Function.injective_id


theorem valid_iff : x.Valid ↔ x.Sep ∧ x.Good :=
  ⟨fun h => ⟨h.sep,h.good⟩,fun h => ⟨h.1,h.2⟩⟩

theorem valid_move_record (q : S.Site) :
    (x + record p f).Valid ↔ (x + record q f).Valid := by
  simp [valid_iff, sep_iff]

@[simp] theorem holds_record : (record (K := K) p f).Holds p f :=
  fun _ _ h => h ⟨p, Setoid.ker f⟩ (by simp) rfl

theorem Holds.mono (h : x.Holds p f) {g : α → C}
    (hg : ∀ ⦃a b⦄, f a = f b → g a = g b) : x.Holds p g :=
  fun _ _ hab => hg (h hab)

theorem Holds.comp (h : x.Holds p f) (g : B → C) : x.Holds p (g ∘ f) :=
  h.mono fun _ _ => congrArg g

theorem Holds.add (h : x.Holds p f) : (x+y).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by simp [hr])

theorem Holds.add_left (h : y.Holds p f) : (x+y).Holds p f :=
  add_comm y x ▸ h.add

theorem holds_sum {s : Finset I} {w : I → Config S K α} {i : I} (hi : i ∈ s)
    (h : (w i).Holds p f) : (∑ j ∈ s, w j).Holds p f :=
  fun _ _ hab => h fun r hr => hab r (by rw [records_sum]; exact Multiset.mem_sum.mpr ⟨_,hi,hr⟩)


section pull

@[simp] theorem pull_record (g : β → α) :
    pull g (record (K := K) p f) = record p (f ∘ g) := by
  ext1 <;> simp [pull]
  rfl

@[simp] theorem pull_mask (g : β → α) (b : Band) (f : α → 𝓞 K) (c s) :
    pull g (mask (S := S) b f c s) = mask b (f ∘ g) c s := by
  ext1 <;> simp [pull, mask]

@[simp] theorem pull_id : pull id x = x := by
  induction x using Config.induction_on <;> simp [*]

theorem pull_pull (g : β → α) (h : γ → β) : pull h (pull g x) = pull (g ∘ h) x := by
  induction x using Config.induction_on <;> simp [*, Function.comp_assoc]

@[simp] theorem good_pull (g : β → α) : (pull g x).Good ↔ x.Good := by
  simp [Good, pull]

@[simp] theorem same_pull (g : β → α) {a b : β} :
    (pull g x).Same a b ↔ x.Same (g a) (g b) := by
  simp [Same, pull]
  rfl

theorem Valid.pull (hx : x.Valid) {g : β → α} (hg : Function.Injective g) :
    (pull g x).Valid :=
  ⟨fun _ _ hab => hg (hx.sep ((same_pull g).mp hab)), (good_pull g).mpr hx.good⟩


theorem Holds.pull (h : x.Holds p f) (g : β → α) :
    (pull g x).Holds p (f ∘ g) :=
  fun _ _ hab => h fun r hr => hab ⟨_, r.eqv.comap g⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩)

theorem Valid.prod {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    (x.prod y).Valid := by
  simp [Config.prod, valid_iff, sep_iff, hx.good, hy.good]
  exact fun _ _ _ _ h1 h2 => ⟨hx.sep h1, hy.sep h2⟩

end pull

@[simp] theorem shift_record (d : ℝ) :
    shift d (record (K := K) p f) = record (Scene.shift d p) f := by
  ext1 <;> simp [shift]

@[simp] theorem shift_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    shift d (mask (S := S) b f c s) = mask b f (c+d) s := by
  ext1 <;> simp [shift, mask]

@[simp] theorem scale_record (d : ℝ) :
    scale d (record (K := K) p f) = record (d • p) f := by
  ext1 <;> simp [scale]

@[simp] theorem scale_mask (d : ℝ) (b : Band) (f : α → 𝓞 K) (c s) :
    scale d (mask (S := S) b f c s) = mask b f (d*c) (d*s) := by
  ext1 <;> simp [scale, mask]


@[simp] theorem shift_zero : shift 0 x = x := by
  induction x using Config.induction_on <;> simp [*]

@[simp] theorem scale_one : scale 1 x = x := by
  induction x using Config.induction_on <;> simp [*]

theorem shift_shift (a b) : shift b (shift a x) = shift (a+b) x := by
  induction x using Config.induction_on <;> simp [*,Scene.shift_shift,add_assoc]

theorem scale_scale {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scale a (scale b x) = scale (a*b) x := by
  induction x using Config.induction_on <;> simp [*,Scene.mul_smul_site ha hb,mul_assoc]

theorem scale_shift (a b) : scale a (shift b x) = shift (a*b) (scale a x) := by
  induction x using Config.induction_on <;> simp [*,Scene.smul_shift,mul_add]

theorem pull_shift (g : β → α) (d) : pull g (shift d x) = shift d (pull g x) := by
  induction x using Config.induction_on <;> simp [*]

theorem pull_scale (g : β → α) (d) : pull g (scale d x) = scale d (pull g x) := by
  induction x using Config.induction_on <;> simp [*]


@[simp] theorem same_shift (d) : (shift d x).Same a b ↔ x.Same a b := by
  simp [Same, shift]

@[simp] theorem same_scale (d) : (scale d x).Same a b ↔ x.Same a b := by
  simp [Same, scale]

@[simp] theorem good_shift (d) : (shift d x).Good ↔ x.Good := by simp [Good,shift]

theorem Good.scale (hx : x.Good) {d} (hd : 0 ≤ d) : (scale d x).Good := by
  simp [Good,Config.scale]
  exact fun z hz => mul_nonneg hd (hx _ hz)

@[simp] theorem valid_shift (d) : (shift d x).Valid ↔ x.Valid := by
  simp [valid_iff, sep_iff]

theorem Valid.scale (hx : x.Valid) {d} (hd : 0 ≤ d) : (scale d x).Valid :=
  ⟨fun _ _ hab => hx.sep ((same_scale d).mp hab), hx.good.scale hd⟩

theorem Holds.shift (h : x.Holds p f) (d) : (shift d x).Holds (Scene.shift d p) f :=
  fun _ _ hab => h fun r hr he =>
    hab ⟨Scene.shift d r.site, r.eqv⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩) (congrArg (Scene.shift d) he)

theorem Holds.scale (h : x.Holds p f) (d) : (scale d x).Holds (d • p) f :=
  fun _ _ hab => h fun r hr he =>
    hab ⟨d • r.site,r.eqv⟩ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩) (congrArg (d • ·) he)


variable {t : ℝ} {z : Config S K α}

theorem Mix.sum {s : Finset I} {x y z : I → Config S K α}
    (h : ∀ i ∈ s, Mix t (x i) (y i) (z i)) :
    Mix t (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mix.refl _
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem Mix.pull (h : Mix t x y z) (g : β → α) :
    Mix t (pull g x) (pull g y) (pull g z) := by
  induction h with
  | refl => exact refl _
  | add _ _ hx hy => simpa using add hx hy
  | record f h => simp only [pull_record]; exact record _ h
  | mask => simp only [pull_mask]; exact mask

theorem Mix.same (h : Mix t x y z) :
    (x.Same a b ↔ y.Same a b) ∧ (x.Same a b ↔ z.Same a b) := by
  induction h with
  | add _ _ hx hy =>
    simp only [same_add]
    exact ⟨and_congr hx.1 hy.1, and_congr hx.2 hy.2⟩
  | _ => simp [Config.mask]

theorem Mix.good (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Good) (hy : y.Good) : z.Good := by
  induction h with
  | refl => exact hx
  | record => simp
  | mask =>
    simp only [good_mask] at *
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  | add _ _ ix iy =>
    rw [good_add] at hx hy ⊢
    exact ⟨ix hx.1 hy.1, iy hx.2 hy.2⟩

theorem Mix.valid (h : Mix t x y z) (ht : t ∈ Set.Icc 0 1)
    (hx : x.Valid) (hy : y.Valid) : z.Valid :=
  ⟨fun _ _ hab => hx.sep (h.same.2.mpr hab), h.good ht hx.good hy.good⟩

end OAI.NumberTheory.RankCircuits.Config
