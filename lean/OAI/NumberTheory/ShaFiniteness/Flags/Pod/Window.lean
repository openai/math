module

public import OAI.NumberTheory.ShaFiniteness.Flags.GateTools

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod
public import OAI.NumberTheory.ShaFiniteness.Flags.Dial
public import OAI.NumberTheory.RankCircuits.NSA.StrongSat

/-!
# Finite window model for payload gates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


abbrev Window := Finset ℕ
abbrev Perm (T : Window) := Equiv.Perm (T → Bool)

namespace Window

open Classical

variable (T : Window)

def render (g : Gate) : Perm T :=
  if h : g.On T then (Reg.raw T).lower h else 1

lemma apply_render {g : Gate} (hg : g.On T) (w : TapeBits) :
    T.render g (fun i => w i) = fun (i : T) => g w i := by
  rw [render, dite_eq_left hg]; exact (Reg.raw T).lower_apply hg w

lemma render_one : T.render 1 = 1 := by
  ext x i
  obtain ⟨w,rfl⟩ := (Reg.raw T).surjective x
  exact congrFun (T.apply_render (Gate.on_one _) w) i

lemma render_mul {g h : Gate} (hg : g.On T) (hh : h.On T) :
    T.render (g*h) = T.render g * T.render h := by
  ext x i
  obtain ⟨w,rfl⟩ := (Reg.raw T).surjective x
  rw [Reg.raw_apply, Equiv.Perm.mul_apply, T.apply_render (hg.mul hh),
    T.apply_render hh, T.apply_render hg]
  rfl

def readout (a : Vec) (i : T) : ℝ := a i

lemma var_eq (a b : Vec) (h : (a - b).support ⊆ T) :
    Real.log 2 * ∑' i, (T.readout a i - T.readout b i)^2 = varianceBits (a - b) := by
  rw [varianceBits_eq h, tsum_fintype]
  exact congrArg (Real.log 2 * ·) (T.sum_attach (fun i => (a i - b i)^2))

/-- Negative totals use complementary partitions. -/
def keys (neg : Bool) (A : Window) : Set ℕ :=
  if neg then (A : Set ℕ)ᶜ else A

def keysIn (neg : Bool) (A : Window) : Finset T :=
  Finset.univ.filter (fun i => ↑i ∈ keys neg A)

def agrees (u : Finset T) (x y : T → Bool) : Prop :=
  ∀ i ∈ u, x i = y i

def pad (x : T → Bool) (i : ℕ) : Bool :=
  if h : i ∈ T then x ⟨_,h⟩ else false

lemma pad_eq (x : T → Bool) (i : T) : T.pad x i = x i := by
  simp [pad, i.2]

lemma agree_pad (neg : Bool) (A : Window) (x y) :
    Agree (keys neg A) (T.pad x) (T.pad y) ↔ T.agrees (T.keysIn neg A) x y := by
  constructor
  · intro h i hi
    simpa only [T.pad_eq] using h i (Finset.mem_filter.mp hi).2
  · intro h i hi; unfold pad
    split
    · exact h _ (by simpa [keysIn])
    · rfl

lemma pad_render {g : Gate} (hg : g.On T) (x) :
    g (T.pad x) = T.pad (T.render g x) := by
  ext i
  unfold pad; split
  · simpa [pad] using! (congrFun (T.apply_render hg (T.pad x)) ⟨i,‹_›⟩).symm
  · rw [hg.out]; simp_all; assumption

variable (u v : Finset T) (p : Perm T)

private lemma card_le
    (h : ∀ x y, T.agrees u x y → T.agrees v (p x) (p y)) :
    v.card ≤ u.card := by
  let f : (T → Bool) → u → Bool := fun x i => x i
  let g : (T → Bool) → v → Bool := fun x i => p x i
  obtain ⟨q,hq⟩ := (Function.factorsThrough_iff (f := f) g).mp fun x y hxy =>
    funext fun i => h _ _ (fun i hi => congrFun hxy ⟨i,hi⟩) i i.2
  have hs : Function.Surjective g := fun y => by
    refine ⟨p.symm (fun i => if hi : i ∈ v then y ⟨_,hi⟩ else false), ?_⟩
    ext i; simp [g]
  rw [hq] at hs
  simpa [pow_le_pow_iff_right₀] using Fintype.card_le_of_surjective q hs.of_comp

lemma exists_coord (h : ∀ x y, T.agrees u x y ↔ T.agrees v (p x) (p y)) :
    ∃ b : Equiv.Perm T, ∀ i, i ∈ u ↔ b i ∈ v := by
  have ca := T.card_le v u p.symm (by intro x y; rw [h]; simp)
  let e : {i // i ∈ u} ≃ {i // i ∈ v} :=
    Fintype.equivOfCardEq (by simpa using ca.antisymm (T.card_le u v p (h · · |>.mp)))
  exact ⟨e.extendSubtype, fun i =>
    ⟨e.extendSubtype_mem i, not_imp_not.mp (e.extendSubtype_not_mem i)⟩⟩

def totalVec (neg : Bool) (A : Window) : Vec := if neg then -ones A else ones A

@[simp] lemma mem_keys (i : T) (A : Window) (neg) :
    i ∈ T.keysIn neg A ↔ ↑i ∈ keys neg A := by simp [keysIn]

lemma split_perm (neg) (A B : Window) {g : Gate} (hg : g.On T)
    (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y)) :
    ∃ (b : Equiv.Perm T) (q : Perm T),
      T.render g = q * Equiv.arrowCongr b (Equiv.refl _) ∧
      (fun i => T.readout (totalVec neg A) (b.symm i)) = T.readout (totalVec neg B) ∧
      (∀ x y, T.agrees (T.keysIn neg B) (q x) (q y) ↔ T.agrees (T.keysIn neg B) x y) := by
  have ht x y : T.agrees (T.keysIn neg A) x y ↔
      T.agrees (T.keysIn neg B) (T.render g x) (T.render g y) := by
    rw [← T.agree_pad, h, T.pad_render hg, T.pad_render hg, T.agree_pad]
  obtain ⟨b,hb⟩ := T.exists_coord _ _ _ ht
  let π : Perm T := Equiv.arrowCongr b (Equiv.refl _)
  refine ⟨b,T.render g * π⁻¹, (inv_mul_cancel_right _ π).symm, ?_, ?_⟩
  · ext i
    have k := hb (b.symm i)
    cases neg <;> simp [keys,not_iff_not] at k <;> simp [readout,totalVec,ones_apply,k]
  · intro x y; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ht]
    change (∀ i ∈ T.keysIn neg A, x (b i) = y (b i)) ↔ _
    simp only [hb]
    symm; exact b.surjective.forall

end Window
end OAI.NumberTheory.ShaFiniteness.Pod
