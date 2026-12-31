module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# The Banach algebra obtained by forcing a single element to have norm ≤ 1
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open UniformSpace

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc

variable {A : Type} [NormedCommRing A]

inductive Wet (x : A) (r : ℝ) : A → Prop
  | zero : 0 ≤ r → Wet x r 0
  | step {a b} : ‖a‖ ≤ r → Wet x r b → Wet x r (a + x * b)

namespace Wet

variable {x a b : A} {r s : ℝ}

lemma base (h : ‖a‖ ≤ r) : Wet x r a :=
  (show a + x * 0 = a by simp) ▸ step h (zero ((norm_nonneg _).trans h))

lemma nonneg (h : Wet x r a) : 0 ≤ r := by induction h <;> assumption

lemma mono (h : Wet x r a) (e : r ≤ s) : Wet x s a := by
  induction h with
  | zero g => exact zero (g.trans e)
  | step g _ ih => exact step (g.trans e) ih

lemma neg (h : Wet x r a) : Wet x r (-a) := by
  induction h with
  | zero e => rw [neg_zero]; exact zero e
  | step g _ ih =>
    rw [neg_add, ←mul_neg]
    exact step (by simpa) ih

lemma shift (h : Wet x r a) : Wet x r (x * a) := by
  rw [←zero_add (x * a)]
  exact step (by simpa using h.nonneg) h

lemma actor (ha : ‖a‖ ≤ r) (hb : Wet x s b) : Wet x (r * s) (a * b) := by
  have r0 := (norm_nonneg _).trans ha
  induction hb with
  | zero e => rw [mul_zero]; exact zero (mul_nonneg r0 e)
  | step h _ ih =>
    rw [mul_add, mul_left_comm a x]
    exact step ((norm_mul_le ..).trans (mul_le_mul ha h (norm_nonneg _) r0)) ih

lemma test {B : Type} [NormedCommRing B] [IsUltrametricDist B]
    (f : A →+* B) (g : ∀ a, ‖f a‖ ≤ ‖a‖) (u : ‖f x‖ ≤ 1)
    (h : Wet x r a) : ‖f a‖ ≤ r := by
  induction h with
  | zero e => simpa
  | step h _ ih =>
    rw [map_add, map_mul]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((g _).trans h)
      ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) u).trans ih)))

variable [IsUltrametricDist A]

lemma add (h : Wet x r a) (g : Wet x r b) : Wet x r (a + b) := by
  induction h generalizing b with
  | zero => simpa
  | step h p ih =>
    cases g with
    | zero => simpa using step h p
    | step k t =>
      rw [add_add_add_comm, ←mul_add]
      exact step ((IsUltrametricDist.norm_add_le_max ..).trans (max_le h k)) (ih t)

lemma mul (h : Wet x r a) (g : Wet x s b) : Wet x (r * s) (a * b) := by
  induction h with
  | zero e => rw [zero_mul]; exact zero (mul_nonneg e g.nonneg)
  | step h _ ih =>
    rw [add_mul, mul_assoc]
    exact (actor h g).add ih.shift

lemma descend (h : ∀ z, ‖z‖ ≤ ‖x * z‖) (g : Wet x r (x * a)) : Wet x r a := by
  generalize e : x * a = u at g
  cases g with
  | zero k => exact base ((h _).trans (by rwa [e, norm_zero]))
  | @step b c k hc =>
    rw [←sub_add_cancel a c]
    have p : ‖a - c‖ ≤ r := (h _).trans (by rwa [mul_sub, e, add_sub_cancel_right])
    exact (base p).add hc

end Wet

namespace Rinse

variable (x : A) {a : A}

def price (a : A) : ℝ := sInf {r | Wet x r a}

lemma lower {r : ℝ} (h : ∀ s, Wet x s a → r ≤ s) : r ≤ price x a :=
  le_csInf ⟨_, Wet.base le_rfl⟩ h

lemma upper {r} (h : Wet x r a) : price x a ≤ r :=
  csInf_le ⟨0, fun _ g => Wet.nonneg g⟩ h

lemma nonneg (a) : 0 ≤ price x a := lower x fun _ => Wet.nonneg

lemma bound (a) : price x a ≤ ‖a‖ := upper x (Wet.base le_rfl)

lemma wet {r} (h : price x a < r) : Wet x r a := by
  obtain ⟨s, g, e⟩ := exists_lt_of_csInf_lt (s:={s | Wet x s a})
    ⟨_, Wet.base le_rfl⟩ h
  exact Wet.mono g e.le

variable [IsUltrametricDist A]

lemma add (a b) : price x (a + b) ≤ max (price x a) (price x b) :=
  le_of_forall_gt_imp_ge_of_dense fun _ h =>
    upper x ((wet x (max_lt_iff.mp h).1).add (wet x (max_lt_iff.mp h).2))

open Filter Topology

lemma mul (a b) : price x (a * b) ≤ price x a * price x b := by
  have e c : Tendsto (fun ε => price x c + ε) (𝓝[>] 0) (𝓝 (price x c)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
      (tendsto_const_nhds (x:=price x c) |>.add (tendsto_id (x:=𝓝 0))))
  apply ge_of_tendsto ((e a).mul (e b))
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact upper x ((wet x (lt_add_of_pos_right _ h)).mul (wet x (lt_add_of_pos_right _ h)))

lemma price_mul_x (h : ∀ z, ‖z‖ ≤ ‖x * z‖) (a) : price x (x * a) = price x a :=
  le_antisymm (lower x fun _ e => upper x e.shift)
    (lower x fun _ e => upper x (Wet.descend h e))

def semi : RingSeminorm A where
  toFun := price x
  map_zero' := le_antisymm (upper x (.zero le_rfl)) (nonneg ..)
  add_le' a b := (add ..).trans (max_le (le_add_of_nonneg_right (nonneg ..))
    (le_add_of_nonneg_left (nonneg ..)))
  neg' a := le_antisymm (lower x fun _ e => upper x e.neg)
    (lower x fun _ e => upper x (by simpa using e.neg))
  mul_le' := mul x

def Washed (_ : A) := A

instance : SeminormedCommRing (Washed x) :=
  show SeminormedCommRing A from
    { (semi x).toSeminormedRing with mul_comm := mul_comm }

structure House where
  ring : Type
  [inst : NormedCommRing ring]
  [complete : CompleteSpace ring]
  enter : A →+* ring
  dense : DenseRange enter
  charge : ∀ a, ‖enter a‖ = price x a
  extend : ∀ {B : Type} [NormedCommRing B] [CompleteSpace B]
    (f : A →+* B), (∀ a, ‖f a‖ ≤ price x a) →
      ∃ g : ring →+* B, (∀ a, g (enter a) = f a) ∧ ∀ y, ‖g y‖ ≤ ‖y‖

attribute [instance] House.inst House.complete

lemma exists_house : Nonempty (House x) := by
  refine ⟨{ ring := Completion (Washed x)
            enter := (Completion.coeRingHom (α:=Washed x))
            dense := Completion.denseRange_coe (α:=Washed x)
            charge := fun a => Completion.norm_coe (E:=Washed x) a
            extend := ?_ }⟩
  intro B _ _ f h
  let f' : Washed x →+* B := f
  have h' : ∀ a, ‖f' a‖ ≤ ‖a‖ := h
  have hf : Continuous f' := by
    refine (LipschitzWith.of_dist_le_mul (K:=1) ?_).continuous
    intro a b
    simpa [dist_eq_norm, ←map_sub] using h' (a - b)
  refine ⟨Completion.extensionHom f' hf, fun a => Completion.extensionHom_coe f' hf a, fun y => ?_⟩
  induction y using Completion.induction_on with
  | hp => exact isClosed_le Completion.continuous_extension.norm continuous_norm
  | ih a => rw [Completion.extensionHom_coe, Completion.norm_coe]; exact h' _

def make : House x := Classical.choice (exists_house x)

namespace House

variable {x} (H : House x)

omit [IsUltrametricDist A] in
lemma norm_le (a) : ‖H.enter a‖ ≤ ‖a‖ := (H.charge a).trans_le (bound ..)

lemma tight (h : ∀ z, ‖z‖ ≤ ‖x * z‖) (y) : ‖H.enter x * y‖ = ‖y‖ := by
  refine H.dense.induction_on y (isClosed_eq (by fun_prop) continuous_norm) ?_
  intro a
  rw [←map_mul, H.charge, H.charge, price_mul_x x h]

instance : IsUltrametricDist H.ring := by
  have s : ∀ a b : H.ring, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
    refine H.dense.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro a b
    rw [←map_add, H.charge, H.charge, H.charge]
    exact add x a b
  constructor
  intro a b c
  simpa [dist_eq_norm] using s (a - b) (b - c)

omit [IsUltrametricDist A] in
lemma lift {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    (f : A →+* B) (h : ∀ a, ‖f a‖ ≤ ‖a‖) (u : ‖f x‖ ≤ 1) :
    ∃ g : H.ring →+* B, (∀ a, g (H.enter a) = f a) ∧ ∀ y, ‖g y‖ ≤ ‖y‖ :=
  H.extend f (fun _ => lower x fun _ => Wet.test f h u)

end House
end Rinse

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Disc
