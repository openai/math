module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Sample

/-!
# A finite keyboard for semantic markers

Fix an arbitrary bank of generators (raw word rows or columns). A marker is
a formal coefficient vector over the stem (convergent complex germs). In the
low orientation it sends a tuple of semantic words to one semantic word,
summed with conjugate coefficients at output. In high it sends one word to a
tuple; coefficients are applied at input because generators need not be
linear over the stem. These maps admit raw code realizing them, in general
not additive before passing to semantics.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open _root_.Filter Noise

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]

variable {κ : Type} [Fintype κ]

section raw

variable (c : Calendar s υ I)

abbrev Keys (κ : Type) := κ → c.Row

abbrev Mark (κ : Type) := κ → c.J

abbrev weight (r : c.Row) (i : υ) : c.Scalar := fun a ↦ r a i

/-- Apply a raw row. -/
def solo (r : c.Row) : (υ → c.Atom) →+ c.Atom where
  toFun y := ∑ i, c.weight r i • y i
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add, Finset.sum_add_distrib]

/-- Apply a raw column. -/
def choir (r : c.Row) : c.Atom →+ (υ → c.Atom) where
  toFun t i := c.weight r i • t
  map_zero' := funext fun _ ↦ smul_zero _
  map_add' _ _ := funext fun _ ↦ smul_add ..

theorem solo_choir (r q : c.Row) (t : c.Atom) :
    c.solo r (c.choir q t) = (show c.Scalar from fun a ↦ r a ⬝ᵥ q a) • t := by
  have h : (show c.Scalar from fun a ↦ r a ⬝ᵥ q a) = ∑ i, c.weight r i * c.weight q i := by
    funext a
    rw [Finset.sum_apply]
    rfl
  rw [h, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun _ _ ↦ (mul_smul ..).symm)

theorem val_add (f g : c.Sample) :
    c.val (fun a t ↦ f a t + g a t) = c.val f + c.val g :=
  map_add _ _ _

theorem val_sub (f g : c.Sample) :
    c.val (fun a t ↦ f a t - g a t) = c.val f - c.val g :=
  map_sub _ _ _

theorem val_sum (f : κ → c.Sample) :
    c.val (fun a t ↦ ∑ i, f i a t) = ∑ i, c.val (f i) := by
  rw [← map_sum]
  refine congrArg _ (funext fun a ↦ funext fun t ↦ ?_)
  simp

theorem val_solo (r : c.Row) (y : ∀ a, ℕ → υ → c.W a) :
    c.val (fun a t ↦ r a ⬝ᵥ y a t) =
      c.solo r (fun i ↦ c.val (fun a t ↦ y a t i)) :=
  c.val_sum (fun i a t ↦ r a i * y a t i)

theorem val_choir (r : c.Row) (z : c.Sample) (i : υ) :
    c.val (fun a t ↦ r a i * z a t) = c.choir r (c.val z) i := rfl

section

variable (r : c.Row) (K : c.Keys κ) (m : κ → c.Scalar)

def Plays : Prop :=
  ∀ᶠ a in c.all, r a = ∑ j, m j a • K j a

theorem Plays.weight {c : Calendar s υ I} {r : c.Row} {K : c.Keys κ} {m : κ → c.Scalar}
    (h : c.Plays r K m) (i) :
    ∀ᶠ a in c.all, c.weight r i a = (∑ j, m j * c.weight (K j) i) a := by
  filter_upwards [h] with a ha
  simp [Calendar.weight, ha]

theorem solo_plays (h : c.Plays r K m) (y) :
    c.solo r y = ∑ j, m j • c.solo (K j) y := by
  change ∑ i, _ = ∑ j, m j • ∑ i, _
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [c.word_congr (h.weight i), Finset.sum_smul]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_smul ..)

theorem choir_plays (h : c.Plays r K m) (t) :
    c.choir r t = ∑ j, c.choir (K j) (m j • t) := by
  funext i
  rw [Finset.sum_apply]
  change c.weight r i • t = _
  rw [c.word_congr (h.weight i), Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [mul_comm, mul_smul]
  rfl

end
end raw

section marker

variable (c : Calendar s υ I) [Fact c.Valid] [Thermal]
variable (R : c.Keys κ)

/-- Low marker sends a tuple of semantic words to one. -/
def listen : c.Mark κ →+ ((υ → c.Atom) →+ c.Atom) where
  toFun m :=
    { toFun := fun y ↦ ∑ j, star (m j) • c.solo (R j) y
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [smul_add, Finset.sum_add_distrib] }
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_smul, Finset.sum_add_distrib]

/-- High marker sends one semantic word to a tuple. -/
def speak : c.Mark κ →+ (c.Atom →+ (υ → c.Atom)) where
  toFun m :=
    { toFun := fun t ↦ ∑ j, c.choir (R j) (m j • t)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [smul_add, Finset.sum_add_distrib] }
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_smul, Finset.sum_add_distrib]

theorem listen_eq (m : c.Mark κ) (y) :
    c.listen R m y = ∑ j, star (m j) • c.solo (R j) y := rfl

theorem speak_eq (m : c.Mark κ) (t) :
    c.speak R m t = ∑ j, c.choir (R j) (m j • t) := rfl

theorem listen_smul (z : c.J) (m : c.Mark κ) (y) :
    c.listen R (z • m) y = star z • c.listen R m y := by
  rw [listen_eq, listen_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, star_mul, mul_comm, mul_smul]

theorem speak_smul (z : c.J) (m : c.Mark κ) (t) :
    c.speak R (z • m) t = c.speak R m (z • t) := by
  rw [speak_eq, speak_eq]
  refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]

theorem listen_single [DecidableEq κ] (j : κ) (y) :
    c.listen R (Pi.single j 1) y = c.solo (R j) y := by
  simp [listen_eq, Pi.single_apply, apply_ite]

theorem speak_single [DecidableEq κ] (j : κ) (t) :
    c.speak R (Pi.single j 1) t = c.choir (R j) t := by
  simp [speak_eq, Pi.single_apply, apply_ite]

theorem listen_speak (T : c.Keys κ) (m n : c.Mark κ)
    (z : κ → κ → c.J)
    (h : ∀ j k, c.Tuned (fun a ↦ R j a ⬝ᵥ T k a) (z j k))
    (t : c.Atom) :
    c.listen R m (c.speak T n t) =
      (∑ j, ∑ k, star (m j) * (z j k * n k)) • t := by
  rw [listen_eq, speak_eq]
  simp_rw [map_sum, Finset.smul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ ↦ Finset.sum_congr rfl (fun k _ ↦ ?_))
  rw [solo_choir, c.smul_tuned (h j k), mul_smul, mul_smul]

theorem listen_plays (r : c.Row) (z : κ → c.Scalar) (hm : c.Plays r R z)
    (m : c.Mark κ) (hz : ∀ j, c.Tuned (z j) (star (m j))) :
    c.listen R m = c.solo r := by
  ext
  rw [listen_eq, c.solo_plays _ _ _ hm]
  exact Finset.sum_congr rfl (fun j _ ↦ (c.smul_tuned (hz j) _).symm)

theorem speak_plays (r : c.Row) (z : κ → c.Scalar) (hm : c.Plays r R z)
    (m : c.Mark κ) (hz : ∀ j, c.Tuned (z j) (m j)) :
    c.speak R m = c.choir r := by
  ext t : 1
  rw [speak_eq, c.choir_plays _ _ _ hm]
  exact Finset.sum_congr rfl (fun j _ ↦ congrArg _ (c.smul_tuned (hz j) _).symm)

/-- Raw low code. -/
def mic (m : c.Mark κ) (a : c.Pane) (y : υ → c.W a) : c.W a :=
  ∑ j, (c.d a.1).pal.lin ((star (m j)).seq a) (R j a ⬝ᵥ y)

/-- Raw high code. -/
def amp (m : c.Mark κ) (a : c.Pane) (t : c.W a) (i : υ) : c.W a :=
  ∑ j, R j a i * (c.d a.1).pal.lin ((m j).seq a) t

theorem val_mic (m : c.Mark κ) (y : ∀ a, ℕ → υ → c.W a) :
    c.val (fun a t ↦ c.mic R m a (y a t)) =
      c.listen R m (fun i ↦ c.val (fun a t ↦ y a t i)) := by
  unfold mic
  rw [val_sum, listen_eq]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [← c.smul_atom (Stem.rep _), c.val_solo]

theorem val_amp (m : c.Mark κ) (z : c.Sample) (i : υ) :
    c.val (fun a t ↦ c.amp R m a (z a t) i) = c.speak R m (c.val z) i := by
  unfold amp
  rw [val_sum, speak_eq, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [c.smul_atom (Stem.rep _)]
  rfl

end marker

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
