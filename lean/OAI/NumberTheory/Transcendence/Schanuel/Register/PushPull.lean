module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Step

/-!
# PP rules for pushes, pulls, strips
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

namespace Register

variable [Finite α]

/-! ## Push and pull -/

section
variable [Finite β]
variable (g : Matrix β α (UltraGerm M.U ℂ))
variable (x : Register M.toScaledFamily n α) (y : Register M.toScaledFamily n β)

lemma arrow_push : Arrow g x (push g x) := map_back (M.quasi_q ..) _ _

lemma arrow_pull : Arrow g (pull g y) y := map_forward (M.quasi_q ..) _ _

lemma push_lower : anchor _ _ 0 ≤ push g x := le_back (M.quasi_q ..) _ _

lemma pull_upper : pull g y ≤ anchor _ _ 1 := forward_le (M.quasi_q ..) _ _

lemma D_push (x x' : Register M.toScaledFamily n α) : D (push g x) (push g x') ≤ D x x' :=
  D_back (M.quasi_q ..) _ _ _

lemma D_pull (y y' : Register M.toScaledFamily n β) : D (pull g y) (pull g y') ≤ D y y' :=
  D_forward (M.quasi_q ..) _ _ _

variable {x y}

lemma band_push {u} (hx : Band 0 u x) : Band 0 u (push g x) :=
  hx.back (M.quasi_q ..)

lemma band_pull {l} (hy : Band l 1 y) : Band l 1 (pull g y) :=
  hy.forward (M.quasi_q ..)

lemma push_mono {x' : Register M.toScaledFamily n α} (hx : x ≤ x') : push g x ≤ push g x' :=
  back_mono (M.quasi_q ..) hx _

lemma pull_mono {y' : Register M.toScaledFamily n β} (hy : y ≤ y') : pull g y ≤ pull g y' :=
  forward_mono (M.quasi_q ..) hy _

variable {g}

lemma push_le_iff : push g x ≤ y ↔ anchor _ _ 0 ≤ y ∧ Arrow g x y :=
  back_le (M.quasi_q ..)

lemma le_pull_iff : x ≤ pull g y ↔ Arrow g x y ∧ x ≤ anchor _ _ 1 :=
  le_forward (M.quasi_q ..)

lemma push_le (hy : anchor _ _ 0 ≤ y) : push g x ≤ y ↔ Arrow g x y :=
  push_le_iff.trans (and_iff_right hy)

lemma le_pull (hx : x ≤ anchor _ _ 1) : x ≤ pull g y ↔ Arrow g x y :=
  le_pull_iff.trans (and_iff_left hx)

lemma Arrow.push_le (a : Arrow g x y) (hy : anchor _ _ 0 ≤ y) : push g x ≤ y :=
  (Register.push_le hy).mpr a

lemma Arrow.le_pull (a : Arrow g x y) (hx : x ≤ anchor _ _ 1) : x ≤ pull g y :=
  (Register.le_pull hx).mpr a

end

lemma push_one [DecidableEq α] {x : Register M.toScaledFamily n α} (hx : anchor _ _ 0 ≤ x) :
    push 1 x = x :=
  le_antisymm ((Arrow.one x).push_le hx) (arrow_one.mp (arrow_push ..))

lemma pull_one [DecidableEq α] {x : Register M.toScaledFamily n α} (hx : x ≤ anchor _ _ 1) :
    pull 1 x = x :=
  le_antisymm (arrow_one.mp (arrow_pull ..)) ((Arrow.one x).le_pull hx)

section
variable [Fintype β] [Finite γ]
variable {g : Matrix β α (UltraGerm M.U ℂ)} {h : Matrix γ β (UltraGerm M.U ℂ)}
variable {x : Register M.toScaledFamily n α} {z : Register M.toScaledFamily n γ}

lemma arrow_from_push (hg : M.Small g) (hh : M.Small h) (hz : anchor _ _ 0 ≤ z) :
    Arrow h (push g x) z ↔ Arrow (h * g) x z := by
  refine ⟨fun a => a.mul (arrow_push ..) hh hg, fun a => ?_⟩
  exact (map_to_back (M.quasi_q ..)).mpr
    ⟨(map_anchor (M.quasi_q ..) _).mono_left hz, a.map.of_near (M.q_mul n hh hg)⟩

lemma arrow_to_pull (hh : M.Small h) (hg : M.Small g) (hx : x ≤ anchor _ _ 1) :
    Arrow g x (pull h z) ↔ Arrow (h * g) x z := by
  refine ⟨fun a => (arrow_pull ..).mul a hh hg, fun a => ?_⟩
  exact (map_from_forward (M.quasi_q ..)).mpr
    ⟨a.map.of_near (M.q_mul n hh hg), (map_anchor (M.quasi_q ..) _).anti_right hx⟩

lemma push_mul (hh : M.Small h) (hg : M.Small g) (x : Register M.toScaledFamily n α) :
    push (h * g) x = push h (push g x) := by
  apply le_antisymm
  · rw [push_le (push_lower ..), ← arrow_from_push hg hh (push_lower ..)]
    exact arrow_push ..
  · rw [push_le (push_lower ..), arrow_from_push hg hh (push_lower ..)]
    exact arrow_push ..

lemma pull_mul (hh : M.Small h) (hg : M.Small g) (z : Register M.toScaledFamily n γ) :
    pull (h * g) z = pull g (pull h z) := by
  apply le_antisymm
  · rw [le_pull (pull_upper ..), arrow_to_pull hh hg (pull_upper ..)]
    exact arrow_pull ..
  · rw [le_pull (pull_upper ..), ← arrow_to_pull hh hg (pull_upper ..)]
    exact arrow_pull ..

end

section
variable [Finite β]
variable (g : Matrix β α (UltraGerm M.U ℂ))
variable (x : Register M.toScaledFamily n α) (y : Register M.toScaledFamily n β)

lemma conj_push :
    conj (push g x) = push (g.map (germConj M.U)) (conj x) := by
  apply le_antisymm
  · rw [conj_le_iff]
    rw [push_le (by rw [← conj_le_iff, conj_anchor]; exact push_lower ..), ← arrow_conj_iff, conj_conj]
    exact arrow_push ..
  · exact (arrow_push ..).conj.push_le (by rw [← conj_le_iff, conj_anchor]; exact push_lower ..)

lemma conj_pull :
    conj (pull g y) = pull (g.map (germConj M.U)) (conj y) := by
  apply le_antisymm
  · exact (arrow_pull ..).conj.le_pull (by rw [conj_le_iff, conj_anchor]; exact pull_upper ..)
  · rw [← conj_le_iff, le_pull (by rw [conj_le_iff, conj_anchor]; exact pull_upper ..),
      ← arrow_conj_iff, conj_conj]
    exact arrow_pull ..

end

/-! ## Strips -/

section
variable (s : α → ι → ℕ) (b : ι → ℕ) (x : Register M.toScaledFamily n α)

lemma map_strip :
    Map (fun i => ComplexDigits.slice (fun j => s j i) (b i)) x (strip s b x) :=
  map_forward (M.quasi_slice ..) _ _

lemma strip_upper : strip s b x ≤ anchor _ _ 1 :=
  forward_le (M.quasi_slice ..) _ _

lemma D_strip (x y : Register M.toScaledFamily n α) : D (strip s b x) (strip s b y) ≤ D x y :=
  D_forward (M.quasi_slice ..) _ _ _

variable {x}

lemma band_strip {l} (hx : Band l 1 x) : Band l 1 (strip s b x) :=
  hx.forward (M.quasi_slice ..)

lemma strip_mono {y : Register M.toScaledFamily n α} (hx : x ≤ y) : strip s b x ≤ strip s b y :=
  forward_mono (M.quasi_slice ..) hx _

variable {s b}

lemma le_strip {y : Register M.toScaledFamily b α} :
    y ≤ strip s b x ↔
      Map (fun i => ComplexDigits.slice (fun j => s j i) (b i)) x y ∧ y ≤ anchor _ _ 1 :=
  le_forward (M.quasi_slice ..)

lemma strip_anchor {u : ℝ} (hu : u ≤ 1) (hf : ∀ᶠ i in M.U, ∀ j, s j i + b i ≤ n i) :
    strip (B := M.toScaledFamily) (n := n) s b (anchor _ _ u) = anchor _ _ u := by
  refine le_antisymm (le_of_map_id ?_) (band_strip s b (band_anchor _ _ le_rfl hu)).lower
  exact ((map_strip ..).comp (map_anchor (M.quasi_injectAt b s n) u)).congr_eventually
    (hf.mono fun _ hi _ => ComplexDigits.slice_injectAt hi _)

lemma strip_own (hx : x ≤ anchor _ _ 1) : strip 0 n x = x := by
  have e (i) (z : ComplexDigits (n i) α) : ComplexDigits.slice (fun _ => 0) (n i) z = z :=
    funext fun _ => Prod.ext (Bits.cut_self _) (Bits.cut_self _)
  exact le_antisymm
    (le_of_map_id ((map_strip ..).congr e))
    (le_strip.mpr ⟨(map_self _).congr (fun i z => (e i z).symm), hx⟩)

variable (s b x)

lemma conj_strip : conj (strip s b x) = strip s b (conj x) := by
  have h (x : Register M.toScaledFamily n α) : conj (strip s b x) ≤ strip s b (conj x) := by
    rw [le_strip, conj_le_iff, conj_anchor]
    refine ⟨(map_from_relabel (.addEquiv _)).mpr ?_, strip_upper ..⟩
    exact ((map_conj _).comp (map_strip ..)).of_near (M.slice_bar ..)
  exact le_antisymm (h x) (conj_le_iff.mp (by simpa using h (conj x)))

lemma strip_strip (t : α → ι → ℕ) (c : ι → ℕ)
    (hf : ∀ᶠ i in M.U, ∀ j, t j i + c i ≤ b i) :
    strip t c (strip s b x) = strip (s + t) c x := by
  refine le_antisymm ?_ ?_
  · exact le_strip.mpr
      ⟨((map_strip ..).comp (map_strip ..)).congr_eventually
        (hf.mono fun _ hi _ => ComplexDigits.slice_slice _ _ _ hi), strip_upper ..⟩
  · refine le_strip.mpr ⟨(map_from_forward (M.quasi_slice ..)).mpr
      ⟨?_, (map_anchor (M.quasi_slice ..) 1).anti_right (strip_upper ..)⟩, strip_upper ..⟩
    exact (map_strip ..).congr_eventually (hf.mono fun _ hi _ => (ComplexDigits.slice_slice _ _ _ hi).symm)

end

end Register

/-! ### Digits supported below a cutoff -/

section
omit [StateSpace.Facts] [DigitScale.Facts]

namespace Bits

variable {n s : ℕ}

def Below (s : ℕ) (x : Bits n) : Prop := x.val < 2^s

lemma below (x : Bits n) : Below n x := ZMod.val_lt _

variable {x : Bits n}

lemma Below.cut_zero (h : Below s x) (b) : cut s b x = 0 := by
  rw [cut, Nat.div_eq_of_lt h, Nat.cast_zero]

lemma Below.cut (h : Below s x) (a b) : Below (s-a) (cut a b x) := by
  rw [Below, cut_val]
  apply (Nat.mod_le ..).trans_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

lemma Below.place {a} (h : Below (s-a) x) (b) : Below s (place a b x) := by
  rw [Below, Bits.place, ZMod.val_natCast]
  apply (Nat.mod_le ..).trans_lt
  rcases le_total a s with ha|ha
  · exact (Nat.mul_lt_mul_of_pos_left h (by positivity : 0 < 2^a)).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le ha])
  · rw [Below, Nat.sub_eq_zero_of_le ha, pow_zero, Nat.lt_one_iff] at h
    rw [h, mul_zero]
    positivity

end Bits

namespace ComplexDigits

variable {n s : ℕ}

def Below (s : ℕ) (x : ComplexDigits n α) : Prop :=
  ∀ i, Bits.Below s (x i).1 ∧ Bits.Below s (x i).2

lemma below (x : ComplexDigits n α) : Below n x :=
  fun _ => ⟨Bits.below _, Bits.below _⟩

variable {x : ComplexDigits n α}

lemma Below.cut_zero (h : Below s x) (b) : cut s b x = 0 :=
  funext fun i => Prod.ext ((h i).1.cut_zero _) ((h i).2.cut_zero _)

lemma Below.cut (h : Below s x) (a b) : Below (s-a) (cut a b x) :=
  fun i => ⟨(h i).1.cut .., (h i).2.cut ..⟩

lemma Below.place {a} (h : Below (s-a) x) (b) : Below s (place a b x) :=
  fun i => ⟨(h i).1.place _, (h i).2.place _⟩

lemma below_place (x : ComplexDigits n α) (b) : Below n (place 0 b x) :=
  Below.place (a := 0) (s := n) (below x) _

end ComplexDigits

end

namespace Register

section
variable (M n) (α : Type) [Finite α] (s a b : ι → ℕ)

lemma map_steps_cut :
    Map (fun i => ComplexDigits.cut (a i) (b i))
      (step M.toScaledFamily n α s) (step M.toScaledFamily b α (s-a)) :=
  map_steps (M.quasi_cut n a b α)
    (Scale.Thin.zero.congr fun _ _ =>
      ((ComplexDigits.below_place _ _).cut _ _ |>.cut_zero _).symm)

lemma map_steps_place :
    Map (fun i => ComplexDigits.place (a i) (n i))
      (step M.toScaledFamily b α (s-a)) (step M.toScaledFamily n α s) :=
  map_steps (M.quasi_place b a n α)
    (Scale.Thin.zero.congr fun i _ =>
      ((ComplexDigits.below_place _ _).place (a := a i) (s := s i) _ |>.cut_zero _).symm)

lemma strip_const_step (hf : ∀ᶠ i in M.U, a i + b i ≤ n i) :
    strip (fun _ => a) b (step M.toScaledFamily n α s) = step M.toScaledFamily b α (s-a) := by
  refine le_antisymm (le_of_map_id ?_) (le_strip.mpr ⟨map_steps_cut .., (band_step ..).upper⟩)
  exact ((map_strip ..).comp (map_steps_place ..)).congr_eventually
    (hf.mono fun _ h => ComplexDigits.cut_place h)

end

end Register

end OAI.NumberTheory.Transcendence.Schanuel
