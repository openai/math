module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Burst
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Calibrated
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Words

/-!
# Scalar readings
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open ArithmeticIntersections

open MT NumberField Filter

variable {B : Bank} {m : Model B} {X Y Z : Type} {H : ℝ} {s : Set ℕ}

namespace Warm

variable {f : Ω → X} {g : Ω → Y}

/-- Nonlinear decoding, by correctness on fibers. -/
lemma decode (hf : Warm m H f) (h : ∀ a b, f a = f b → g a = g b) : Warm m H g := by
  have : Nonempty Y := ⟨g 0⟩
  have ht : g.FactorsThrough f := fun _ _ => h _ _
  obtain ⟨d,rfl⟩ := (Function.factorsThrough_iff _).mp ht
  exact hf.map d

variable [Meter B]

lemma const (x : X) : Warm m H (fun _ => x) := m.tap_const _ _

lemma zero [Zero X] : Warm m H (0 : Ω → X) := Warm.const _

lemma subsingleton [Subsingleton X] (f : Ω → X) : Warm m H f :=
  (show (fun _ => f 0) = f from Subsingleton.elim ..) ▸ Warm.const _

lemma weaken {H'} (hf : Warm m H f) (h : H' ≤ H) : Warm m H' f :=
  hf.mono (reg_const _) (reg_const _) (Eventually.of_forall (fun _ => h))

lemma pair' (hf : Warm m H f) (hg : Warm m H g) :
    Warm m H (fun ω => (f ω,g ω)) :=
  hf.pair hg (IsTap.const _)

lemma map₂ (hf : Warm m H f) (hg : Warm m H g) (e : X → Y → Z) :
    Warm m H (fun ω => e (f ω) (g ω)) :=
  (hf.pair' hg).map (Function.uncurry e)

lemma add [Add X] {g : Ω → X} (hf : Warm m H f) (hg : Warm m H g) :
    Warm m H (f+g) := hf.map₂ hg (· + ·)

lemma sub [Sub X] {g : Ω → X} (hf : Warm m H f) (hg : Warm m H g) :
    Warm m H (f-g) := hf.map₂ hg (· - ·)

lemma left [AddGroup X] {g : Ω → X} (h : Warm m H (f+g)) (hg : Warm m H g) :
    Warm m H f := by simpa only [add_sub_cancel_right] using h.sub hg

lemma right [AddCommGroup X] {g : Ω → X} (h : Warm m H (f+g)) (hf : Warm m H f) :
    Warm m H g := by rw [add_comm] at h; exact h.left hf

lemma sum [AddCommMonoid X] {ι : Type*} {I : Finset ι} {f : ι → Ω → X}
    (h : ∀ i ∈ I, Warm m H (f i)) :
    Warm m H (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Warm.zero
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma usesCtx (hf : Uses s f) : UsesCtx s (fun m : Model B => Warm m H f) :=
  UsesCtx.tap (IsTap.const _) hf

end Warm

/-! ## Many-component decoding -/

/-- Predicate with nonlinear combining. -/
structure Combines (P : ∀ {X : Type}, (Ω → X) → Prop) : Prop where
  const {X : Type} (x : X) : P (fun _ => x)
  map {X Y : Type} {f : Ω → X} : P f → ∀ d : X → Y, P (d ∘ f)
  pair {X Y : Type} {f : Ω → X} {g : Ω → Y} : P f → P g → P (fun ω => (f ω, g ω))

namespace Combines

variable {P : ∀ {X : Type}, (Ω → X) → Prop}

lemma decode (h : Combines P) {f : Ω → X} {g : Ω → Y}
    (hf : P f) (e : ∀ a b, f a = f b → g a = g b) : P g := by
  have : Nonempty Y := ⟨g 0⟩
  have ht : g.FactorsThrough f := fun _ _ => e _ _
  obtain ⟨d,rfl⟩ := (Function.factorsThrough_iff _).mp ht
  exact h.map hf d

lemma encode_finset {ι : Type*} (h : Combines P) (I : Finset ι) {X : ι → Type}
    (f : ∀ i, Ω → X i) (hf : ∀ i ∈ I, P (f i)) :
    ∃ (Z : Type) (g : Ω → Z), P g ∧ ∀ a b, g a = g b → ∀ i ∈ I, f i a = f i b := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨Unit,_,h.const (), by simp⟩
  | insert i I _ ih =>
    simp only [Finset.forall_mem_insert] at hf ⊢
    obtain ⟨_,_,hg,e⟩ := ih hf.2
    exact ⟨_,_,h.pair hf.1 hg, fun a b he => ⟨(Prod.mk.inj he).1,e _ _ (Prod.mk.inj he).2⟩⟩

lemma decode_finset {ι : Type*} (h : Combines P) (I : Finset ι) {X : ι → Type}
    (f : ∀ i, Ω → X i) (hf : ∀ i ∈ I, P (f i)) {g : Ω → Y}
    (e : ∀ a b, (∀ i ∈ I, f i a = f i b) → g a = g b) : P g := by
  obtain ⟨_,_,hp,he⟩ := h.encode_finset I f hf
  exact h.decode hp (fun a b hz => e a b (he a b hz))

lemma decode_all {ι : Type*} [Finite ι] (h : Combines P) {X : ι → Type}
    (f : ∀ i, Ω → X i) (hf : ∀ i, P (f i)) {g : Ω → Y}
    (e : ∀ a b, (∀ i, f i a = f i b) → g a = g b) : P g := by
  cases nonempty_fintype ι
  exact h.decode_finset Finset.univ f (fun i _ => hf i)
    (fun _ _ he => e _ _ (fun i => he i (Finset.mem_univ i)))

lemma pi {ι : Type} [Finite ι] (h : Combines P) {X : ι → Type}
    (f : ∀ i, Ω → X i) (hf : ∀ i, P (f i)) : P (fun ω i => f i ω) :=
  h.decode_all f hf (fun _ _ => funext)

lemma uses (s) : Combines (Uses s) :=
  ⟨ReadsOnly.const, ReadsOnly.map, ReadsOnly.pair⟩

variable [Meter B] (m)

lemma tap {p} (hp : IsTap p) : Combines (m.Tap p) :=
  ⟨m.tap_const p, Model.Tap.map, fun hf hg => hf.pair hg hp⟩

lemma warm (H) : Combines (Warm m H) := tap m (IsTap.const H)

lemma hot : Combines (m.Hot) :=
  ⟨fun x _ => m.tap_const _ x, Model.Hot.map, Model.Hot.pair⟩

lemma typeOn {s} (hs : Region s) : Combines (m.TypeOn s) :=
  ⟨fun x _ _ => m.tap_const _ x, Model.TypeOn.map, fun hf hg => hf.pair hg hs⟩

end Combines

/-! ## Digit decoding -/

variable {K : GField} {p : Nat.Primes} {n i j : ℕ}

lemma digits_apply (p : Nat.Primes) (n) (x : Ω → 𝓞 K) (a) :
    digits p n x a = red K p n (x a) := rfl

namespace Warm

variable {x : Ω → 𝓞 K}

lemma digits (hx : Warm m H x) (p n) : Warm m H (Pulse.digits p n x) :=
  hx.map _

lemma through (hx : Warm m H (Pulse.digits p n x)) (hi : i ≤ n) :
    Warm m H (Pulse.digits p i x) := by
  refine hx.decode (fun a b h => ?_)
  rw [digits_apply,digits_apply] at h ⊢
  rw [← shorten_red hi,← shorten_red hi (x b),h]

lemma shifted_iff (eq : i+j = n) :
    Warm m H (Pulse.digits p n ((p : Ω → 𝓞 K)^i * x)) ↔ Warm m H (Pulse.digits p j x) := by
  constructor
  · exact fun h => h.decode (fun _ _ => (red_shift_eq eq).mp)
  · exact fun h => h.decode (fun _ _ => (red_shift_eq eq).mpr)

lemma none [Meter B] : Warm m H (Pulse.digits p 0 x) := by
  have := subsingleton_word_zero K p
  exact Warm.subsingleton _

end Warm

/-- Warmth of a basis-combined rational output through a given precision. -/
lemma warm_combo [Meter B] (x : OKMod.Index K → Ω → 𝓞 Q) :
    Warm m H (digits p n (fun a => combo K (fun i => x i a))) ↔
      ∀ i, Warm m H (digits p n (x i)) := by
  constructor
  · intro h i
    apply h.decode
    intro a b e
    rw [digits_apply,digits_apply] at e ⊢
    exact red_combo_eq.mp e i
  · intro h
    apply (Combines.warm m H).decode_all (fun i => digits p n (x i)) h
    intro a b e
    rw [digits_apply,digits_apply]
    exact red_combo_eq.mpr e

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
