module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Pi
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Transport
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Products
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Exactness

/-!
# Restrict a batch to one interval (and finite mass)

We use subtypes to bridge. For `a` in the stratospheric object
space, `a.val` gives the unrestricted object, `a.property` its band.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable {ι : Type} [Digit] [Arena.Facts] {B : Batch ι} {X Y : ι → Type}

omit [Arena.Facts] in
theorem Batch.mass_eq (B : Batch ι) (X : ι → Type) [B.Narrow X] :
    B.mass X = algebraMap ℝ _ (B.span X) :=
  trim_tendsto_iff.mpr (B.tendsto_span X)

variable [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Obj

variable [B.Narrow X] [B.Narrow Y]

theorem length_anchor_eq (B : Batch ι) (X : ι → Type)
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [B.Narrow X] (t : ℝ) :
    (anchor B X t).length = algebraMap ℝ _ (t * B.span X) := by
  rw [length_anchor, B.mass_eq, map_mul]

theorem lift_length (a : Obj B X) : algebraMap ℝ _ a.length.toReal = a.length := by
  obtain ⟨l,u,h⟩ := a.exists_band
  symm
  exact trim_bounded ((length_anchor_eq B X l).symm.trans_le (length_mono h.lower))
    ((length_mono h.upper).trans_eq (length_anchor_eq B X u))

/-- Length relative to anchor l, in (u-l) units. -/
def size (l u : ℝ) (a : Obj B X) : ℝ :=
  (a.length.toReal - l * B.span X) / (u - l)

theorem size_strictMono (l u : ℝ) (h : l < u) :
    StrictMono (size l u (B := B) (X := X)) := by
  intro a b hab
  apply (div_lt_div_iff_of_pos_right (sub_pos.mpr h)).mpr
  apply (sub_lt_sub_iff_right _).mpr
  rw [← (algebraMap_strictMono (Ht B.U)).lt_iff_lt, lift_length, lift_length]
  exact length_strictMono hab

variable (l u : ℝ)

variable (B X) in
theorem size_anchor_lower : (anchor B X l).size l u = 0 := by
  rw [size, length_anchor_eq, Ht.toReal_ofReal, sub_self, zero_div]

variable (B X) in
theorem size_anchor_upper (h : l < u) : (anchor B X u).size l u = B.span X := by
  rw [size, length_anchor_eq, Ht.toReal_ofReal, ← sub_mul,
    mul_div_cancel_left₀ _ (sub_pos.mpr h).ne']

theorem size_pack (a : Obj B X) (b : Obj B Y) :
    (a.pack b).size l u = a.size l u + b.size l u := by
  have h : (a.pack b).length.toReal = a.length.toReal + b.length.toReal := by
    apply (algebraMap_strictMono (Ht B.U)).injective
    rw [map_add, lift_length, lift_length, lift_length, length_pack]
  rw [size, size, size, h, Scale.span_prod, mul_add, add_sub_add_comm, add_div]

theorem size_packPi {J : Type} [Fintype J] {V : J → ι → Type}
    [∀ j i, Alphabet (V j i)] [∀ j i, AddCommGroup (V j i)] [∀ j, B.Narrow (V j)]
    (a : ∀ j, Obj B (V j)) :
    (packPi a).size l u = ∑ j, (a j).size l u := by
  have h : (packPi a).length.toReal = ∑ j, (a j).length.toReal := by
    apply (algebraMap_strictMono (Ht B.U)).injective
    simp only [map_sum, lift_length]
    exact length_packPi _
  simp only [size, h, Scale.span_pi, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

omit [B.Narrow X] [B.Narrow Y] in
theorem size_relabel {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) (a : Obj B X) :
    (relabel e a).size l u = a.size l u := by
  rw [size, size, length_relabel he, B.span_equiv e]

omit [B.Narrow X] in
theorem size_grade {Z : ι → Type}
    [∀ i, Alphabet (Z i)] [∀ i, AddCommGroup (Z i)] [B.Narrow Z]
    {e : ∀ i, X i ≃ Y i × Z i} (he : Tile e) (a : Obj B X) :
    (gradeQ e a).size l u + (gradeK e a).size l u = a.size l u := by
  rw [← size_pack, size, size, length_pack, length_grade he, B.span_equiv e]

end Obj

namespace Batch

abbrev Window (B : Batch ι) (l u : ℝ) (X : ι → Type)
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] :=
  {a : Obj B X // a.Band l u}

def stratos (B : Batch ι) (l u : ℝ) (h : l < u) : LabelOperators B.toScale where
  Obj X := B.Window l u X
  bounds := {
    top := ⟨_, Obj.band_anchor _ _ h.le le_rfl⟩
    bot := ⟨_, Obj.band_anchor _ _ le_rfl h.le⟩
    le_top x := x.property.upper
    bot_le x := x.property.lower
  }
  Map f a b := Obj.Map (fun i => f i) a.val b.val
  arrow_id_iff := Obj.map_id_iff
  arrow_comp := Obj.Map.comp
  arrow_congr hf h := hf.congr_eventually (h.mono fun _ hi p => by rw [hi])
  arrow_add := Obj.Map.add
  arrow_neg := Obj.Map.neg
  arrow_zero _ _ := Obj.Map.zero ..
  arrow_top f b := Obj.map_of_bounds (.addHom f) le_rfl b.property.upper
  arrow_bot f a := Obj.map_of_bounds (.addHom f) a.property.lower le_rfl

  pack a b := ⟨_, a.property.pack b.property⟩
  arrow_fst _ _ := Obj.map_fst ..
  arrow_snd _ _ := Obj.map_snd ..
  arrow_inl _ _ := Obj.map_inl ..
  arrow_inr _ _ := Obj.map_inr ..

  packPi a := ⟨_, Obj.Band.packPi h.le fun j => (a j).property⟩
  arrow_eval _ _ := Obj.map_eval ..
  arrow_single a j := Obj.map_single (fun k => (a k).val) j

  run e a := ⟨_, a.property.relabel (.addEquiv e)⟩
  arrow_run e _ := Obj.map_relabel (.addEquiv e) _
  arrow_run_symm e _ := Obj.map_relabel_symm (.addEquiv e) _

  gradeQ _ he a := ⟨_, a.property.gradeQ he⟩
  gradeK _ he a := ⟨_, a.property.gradeK he⟩
  arrow_gradeQ_iff _ he _ _ _ := Obj.map_gradeQ he
  arrow_gradeK_iff _ he _ _ _ := Obj.map_gradeK he

  size a := a.val.size l u
  size_bot := Obj.size_anchor_lower ..
  size_top := Obj.size_anchor_upper _ _ _ _ h
  size_strictMono := fun hab => Obj.size_strictMono l u h hab
  size_pack _ _ := Obj.size_pack ..
  size_packPi _ := Obj.size_packPi ..
  size_run e _ := Obj.size_relabel l u (.addEquiv e) _
  size_grade _ he _ := Obj.size_grade l u he _

variable (B) [B.Narrow X] [B.Narrow Y] {l u : ℝ} (h : l < u)

local notation "T" => B.stratos l u h

variable (X) in
theorem bot_val : (⊥ : (T).Obj X).val = Obj.anchor B X l := rfl

variable (X) in
theorem top_val : (⊤ : (T).Obj X).val = Obj.anchor B X u := rfl

theorem pack_val (a : (T).Obj X) (b : (T).Obj Y) :
    ((T).pack a b).val = a.val.pack b.val := rfl

theorem packPi_val {J : Type} [Finite J] {V : J → ι → Type}
    [∀ j i, Alphabet (V j i)] [∀ j i, AddCommGroup (V j i)] [∀ j, B.Narrow (V j)]
    (a : ∀ j, (T).Obj (V j)) :
    ((T).packPi a).val = Obj.packPi (fun j => (a j).val) := rfl

theorem size_val (a : (T).Obj X) : (T).size a = a.val.size l u := rfl

theorem arrow_val (f : ∀ i, X i →+ Y i) (a : (T).Obj X) (b : (T).Obj Y) :
    (T).Map f a b ↔ Obj.Map (fun i => f i) a.val b.val := Iff.rfl

theorem le_val (a b : (T).Obj X) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

theorem run_val (e : ∀ i, X i ≃+ Y i) (a : (T).Obj X) :
    ((T).run e a).val = a.val.relabel (fun i => (e i).toEquiv) := rfl

theorem boxQ_val (f : ∀ i, X i →+ Y i) (a : (T).Obj X) (b : (T).Obj Y) :
    ((T).boxQ f a b).val = Obj.boxQ (fun i => f i) a.val b.val :=
  (Obj.boxQ_of_additive (fun i => map_add (f i)) ..).symm

theorem boxK_val (f : ∀ i, X i →+ Y i) (a : (T).Obj X) (b : (T).Obj Y) :
    ((T).boxK f a b).val = Obj.boxK (fun i => f i) a.val b.val :=
  (Obj.boxK_of_additive (fun i => map_add (f i)) ..).symm

theorem forward_val (f : ∀ i, X i →+ Y i) (a : (T).Obj X) :
    ((T).forward f a).val = a.val.forward (fun i => f i) u := by
  rw [LabelOperators.forward, B.boxQ_val, B.top_val, Obj.forward_def]

theorem back_val (f : ∀ i, X i →+ Y i) (b : (T).Obj Y) :
    ((T).back f b).val = b.val.back (fun i => f i) l := by
  rw [LabelOperators.back, B.boxK_val, B.bot_val, Obj.back_def]

theorem sup_val (a a' : (T).Obj X) : (a ⊔ a').val = a.val ⊔ a'.val :=
  (B.boxK_val h (fun _ => .id _) a a').trans (Obj.boxK_id ..)

theorem inf_val (a a' : (T).Obj X) : (a ⊓ a').val = a.val ⊓ a'.val :=
  (B.boxQ_val h (fun _ => .id _) a a').trans (Obj.boxQ_id ..)

end Batch
end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates
