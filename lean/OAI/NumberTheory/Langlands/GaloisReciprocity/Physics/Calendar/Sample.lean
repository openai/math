module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Stem

/-!
# The semantic word

Take arbitrary samples of a word indexed by the naturals (no law required).
Quotient by samples with small range. The linear simulators give this quotient
an honest module structure over convergent complex scalars.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open SetTheory.Langlands

open _root_.Filter Noise

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]

variable (c : Calendar s υ I)

abbrev W (a : c.Pane) := (c.d a.1).W

abbrev Scalar := ∀ a : c.Pane, c.W a

/-- Small range. -/
def Small {V : c.Pane → Type} (f : ∀ a, ℕ → V a) : Prop :=
  ∃ n : ℕ, ∀ᶠ a in c.all, Few (listSize (c.d a.1).k ^ n) (f a)

namespace Small

variable {c} {V V' : c.Pane → Type} {f : ∀ a, ℕ → V a} {g : ∀ a, ℕ → V' a}

theorem map (h : c.Small f) (p : ∀ a, V a → V' a) :
    c.Small (fun a t ↦ p a (f a t)) := by
  obtain ⟨n,h⟩ := h
  exact ⟨n, h.mono fun a ha ↦ ha.map (p a)⟩

theorem pair (hf : c.Small f) (hg : c.Small g) : c.Small (fun a t ↦ (f a t, g a t)) := by
  obtain ⟨n,hf⟩ := hf
  obtain ⟨m,hg⟩ := hg
  refine ⟨n+m, ?_⟩
  filter_upwards [hf,hg] with a ha hb
  rw [pow_add]
  exact ha.pair hb

theorem pi {ι : Type} [Fintype ι] {V : c.Pane → ι → Type} {f : ∀ a, ℕ → ∀ i, V a i}
    (h : ∀ i, c.Small (fun a t ↦ f a t i)) : c.Small f := by
  choose n hn using h
  refine ⟨∑ i, n i, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hn] with a ha
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Few.pi ha

theorem of_few (h : ∀ᶠ a in c.all, Few (listSize (c.d a.1).k) (f a)) : c.Small f :=
  ⟨1, by simpa only [pow_one] using h⟩

theorem of_zero [∀ a, Zero (V a)] (h : ∀ᶠ a in c.all, f a = 0) : c.Small f := by
  refine ⟨0, h.mono fun _ ha ↦ ?_⟩
  rw [ha, pow_zero]
  exact Few.const _

end Small

abbrev Sample := ∀ a : c.Pane, ℕ → c.W a

def cheap : AddSubgroup c.Sample where
  carrier := { f | c.Small f }
  zero_mem' := .of_zero (Eventually.of_forall fun _ ↦ rfl)
  add_mem' hf hg := (Small.pair hf hg).map (fun _ p ↦ p.1 + p.2)
  neg_mem' hf := Small.map hf (fun _ ↦ (-·))

/-- Semantic word. -/
def Atom := c.Sample ⧸ c.cheap

instance : AddCommGroup c.Atom := inferInstanceAs (AddCommGroup (c.Sample ⧸ c.cheap))

def val : c.Sample →+ c.Atom := QuotientAddGroup.mk' c.cheap

theorem val_surjective : Function.Surjective c.val := QuotientAddGroup.mk'_surjective _

theorem val_zero {f : c.Sample} : c.val f = 0 ↔ c.Small f :=
  QuotientAddGroup.eq_zero_iff f

theorem val_eq {f g : c.Sample} : c.val f = c.val g ↔ c.Small (f - g) := by
  rw [← sub_eq_zero, ← map_sub, val_zero]

theorem val_congr {f g : c.Sample} (h : ∀ᶠ a in c.all, f a = g a) : c.val f = c.val g :=
  c.val_eq.mpr (.of_zero (h.mono fun _ ha ↦ sub_eq_zero.mpr ha))

section

variable (p : ∀ a : c.Pane, c.W a → c.W a)

def evalOn (p : ∀ a : c.Pane, c.W a → c.W a) (f : c.Sample) : c.Sample :=
  fun a t ↦ p a (f a t)

def ReadsAdd : Prop :=
  ∀ f g, c.val (c.evalOn p (f + g)) = c.val (c.evalOn p f) + c.val (c.evalOn p g)

def actor (hp : c.ReadsAdd p) : AddMonoid.End c.Atom :=
  QuotientAddGroup.lift c.cheap
    { toFun := fun f ↦ c.val (c.evalOn p f)
      map_add' := hp
      map_zero' := c.val_zero.mpr
        (Small.map (show c.Small (0 : c.Sample) from c.cheap.zero_mem) p) }
    (by intro f hf; exact c.val_zero.mpr (Small.map hf p))

theorem actor_val (hp : c.ReadsAdd p) (f) :
    c.actor p hp (c.val f) = c.val (c.evalOn p f) := rfl

end

def wordAction (w : c.Scalar) : AddMonoid.End c.Atom :=
  c.actor (fun a x ↦ w a * x) (by
    intro f g
    rw [← map_add]
    exact congrArg _ (funext fun _ ↦ funext fun _ ↦ mul_add ..))

instance : Module c.Scalar c.Atom where
  smul w x := c.wordAction w x
  one_smul x := by
    obtain ⟨f,rfl⟩ := c.val_surjective x
    exact congrArg c.val (funext fun _ ↦ funext fun _ ↦ one_mul _)
  mul_smul w z x := by
    obtain ⟨f,rfl⟩ := c.val_surjective x
    exact congrArg c.val (funext fun _ ↦ funext fun _ ↦ mul_assoc ..)
  smul_zero w := map_zero (c.wordAction w)
  smul_add w := map_add (c.wordAction w)
  zero_smul x := by
    obtain ⟨f,rfl⟩ := c.val_surjective x
    exact Eq.trans (congrArg c.val (funext fun _ ↦ funext fun _ ↦ zero_mul _))
      (map_zero c.val)
  add_smul w z x := by
    obtain ⟨f,rfl⟩ := c.val_surjective x
    refine Eq.trans (congrArg c.val (funext fun _ ↦ funext fun _ ↦ add_mul ..)) ?_
    exact map_add c.val _ _

theorem smul_word (w : c.Scalar) (f : c.Sample) :
    w • c.val f = c.val (fun a t ↦ w a * f a t) := rfl

theorem word_congr {w v : c.Scalar} (h : ∀ᶠ a in c.all, w a = v a) (x : c.Atom) :
    w • x = v • x := by
  obtain ⟨f,rfl⟩ := c.val_surjective x
  rw [smul_word, smul_word]
  exact c.val_congr (h.mono fun a e ↦ by simp [e])

abbrev J := Stem c.all

theorem pane_tendsto : Tendsto (fun a : c.Pane ↦ a.1) c.all c.u := tendsto_comap

variable [Fact c.Valid]

theorem valid : c.Valid := Fact.out

theorem tendsto_bound : Tendsto (fun a : c.Pane ↦ bound (c.d a.1).k) c.all atTop :=
  Real.tendsto_exp_atTop.comp <| (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.87)).comp <|
    tendsto_natCast_atTop_atTop.comp (c.valid.large.comp c.pane_tendsto)

theorem seq_norm_le (z : c.J) : ∀ᶠ a in c.all, ‖z.seq a‖ ≤ bound (c.d a.1).k := by
  obtain ⟨b,hb⟩ := exists_gt ‖Stem.std z‖
  filter_upwards [z.rep.tendsto.norm.eventually (ge_mem_nhds hb),
    c.tendsto_bound.eventually (eventually_ge_atTop b)]
  exact fun _ h h' ↦ le_trans h h'

variable [Thermal]

theorem good (n : ℕ) : ∀ᶠ a in c.all, (c.d a.1).pal.Good n := by
  refine c.pane_tendsto.eventually (show ∀ᶠ i in c.u, (c.d i).pal.Good n from ?_)
  filter_upwards [c.valid.large.eventually (eventually_good s n), c.valid.eventually]
  exact fun _ h h' ↦ h _ h'.ready.den

def turn (z : c.J) : AddMonoid.End c.Atom :=
  c.actor (fun a ↦ (c.d a.1).pal.lin (z.seq a)) (by
    intro f g
    rw [← map_add]
    apply c.val_eq.mpr
    apply Small.of_few
    filter_upwards [c.good 0, c.seq_norm_le z] with a ha hz
    refine ((ha.lin_fewAdd hz).errors (f a) (g a)).congr ?_
    intro t
    rw [sub_sub]
    rfl)

theorem turn_val {z : c.J} {s : c.Pane → ℂ} (hs : z.Rep s) (f : c.Sample) :
    c.turn z (c.val f) = c.val (fun a t ↦ (c.d a.1).pal.lin (s a) (f a t)) := by
  rw [turn, actor_val]
  apply c.val_congr
  filter_upwards [z.rep.rep_iff.mp hs] with a e
  funext t
  simp [evalOn, e]

omit [Fact c.Valid] [Thermal] in
/-- Common interpretation of scalar and stem. -/
def Tuned (w : c.Scalar) (z : c.J) : Prop :=
  ∀ᶠ a in c.all, ∃ x, (c.d a.1).Modest x ∧ (c.d a.1).red x = w a ∧ s.σ x = z.seq a

omit [Fact c.Valid] [Thermal] in
theorem tuned_one : c.Tuned 1 1 := by
  filter_upwards [(Stem.rep 1 (F := c.all)).rep_iff.mp Stem.rep_one] with a ha
  refine ⟨1, ⟨1, den_one _, ⟨by simp, by simp; exact isIntegral_one, fun _ ↦ ?_⟩⟩, ?_, by rw [map_one]; exact ha.symm⟩
  · rw [map_one, norm_one]
    exact one_le_bound _
  · simp [Instrument.red]

theorem turn_tuned {w : c.Scalar} {z : c.J} (h : c.Tuned w z) (x : c.Atom) :
    c.turn z x = w • x := by
  obtain ⟨f,rfl⟩ := c.val_surjective x
  rw [c.turn_val z.rep, smul_word]
  apply c.val_eq.mpr
  apply Small.of_few
  filter_upwards [c.good 0, h] with a ha ht
  obtain ⟨u, ⟨d,hd,hu⟩,hw,hz⟩ := ht
  change Few _ (fun t ↦ (c.d a.1).pal.lin (z.seq a) (f a t) - w a * f a t)
  rw [← hw, ← hz]
  exact (ha.lin_coeff hd hu).comp (f a)

instance : Module c.J c.Atom where
  smul z x := c.turn z x
  smul_zero z := map_zero (c.turn z)
  smul_add z := map_add (c.turn z)
  one_smul x := (c.turn_tuned c.tuned_one x).trans (one_smul _ _)
  mul_smul z w x := by
    obtain ⟨f,rfl⟩ := c.val_surjective x
    change c.turn _ _ = c.turn z (c.turn w _)
    rw [c.turn_val (z.rep.mul w.rep), c.turn_val w.rep, c.turn_val z.rep]
    apply c.val_eq.mpr
    apply Small.of_few
    filter_upwards [c.good 0, c.seq_norm_le z, c.seq_norm_le w] with a h hz hw
    exact (h.lin_mul hz hw).comp (f a)
  zero_smul x := by
    obtain ⟨f,rfl⟩ := c.val_surjective x
    change c.turn 0 _ = 0
    rw [c.turn_val Stem.rep_zero]
    convert map_zero c.val using 2
    funext a t
    exact (exact_palette ..).lin_zero _
  add_smul z w x := by
    obtain ⟨f,rfl⟩ := c.val_surjective x
    change c.turn _ _ = c.turn _ _ + c.turn _ _
    rw [c.turn_val (z.rep.add w.rep), c.turn_val w.rep, c.turn_val z.rep, ← map_add]
    apply c.val_eq.mpr
    apply Small.of_few
    filter_upwards [c.good 0, c.seq_norm_le z, c.seq_norm_le w] with a h hz hw
    refine ((h.lin_add hz hw).comp (f a)).congr (fun t ↦ ?_)
    rw [sub_sub]
    rfl

theorem smul_tuned {w : c.Scalar} {z : c.J} (h : c.Tuned w z) (x : c.Atom) :
    w • x = z • x :=
  (c.turn_tuned h x).symm

theorem smul_atom {z : c.J} {p : c.Pane → ℂ} (h : z.Rep p) (f : c.Sample) :
    z • c.val f = c.val (fun a t ↦ (c.d a.1).pal.lin (p a) (f a t)) :=
  c.turn_val h f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
