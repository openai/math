module

public import OAI.NumberTheory.Langlands.Noise.Register
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.EN.FinitePiece
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
public import OAI.NumberTheory.Langlands.FinLaw.TV

/-!
# Channel states

Interface for Paper 8 lem:packet-channel and lem:threshold-shannon.
`Noise.Channel` on finite nonempty types. `Channel.state G C` lives
on the input register. `Channel.laws hG` describes the state construction
for any physical register geometry `G`, assuming the target `Channels`.

Consequences (including additive-noise caps) in `Noise.Channel.More`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise

open EN Lab FinLaw

/-- Conditional output law given input, with uniform-to-uniform condition. -/
structure Channel (α β : Type) [Finite α] [Nonempty α] [Finite β] [Nonempty β] where
  kernel : α → FinLaw β
  balance : (unif α).bind kernel = unif β

namespace Channel

variable {α β γ δ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
  [Finite γ] [Nonempty γ] [Finite δ] [Nonempty δ]

instance : CoeFun (Channel α β) (fun _ => α → FinLaw β) := ⟨kernel⟩
attribute [coe] kernel

@[ext] lemma ext {C D : Channel α β} (h : ∀ x, C x = D x) : C = D := by
  cases C; cases D; cases funext h; rfl

/-- Mean total variation distance of outputs. -/
def tv (C D : Channel α β) : ℝ :=
  (unif α).expect (fun x => (C x).tv (D x))

lemma tv_nonneg (C D : Channel α β) : 0 ≤ C.tv D :=
  expect_nonneg _ (fun _ _ => FinLaw.tv_nonneg ..)

lemma tv_self (C : Channel α β) : C.tv C = 0 := by simp [tv]

instance : TopologicalSpace (Channel α β) := .induced kernel inferInstance

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Channel α β} :
    Continuous f ↔ ∀ x : α, Continuous fun t => f t x := by
  exact continuous_induced_rng.trans continuous_pi_iff

@[fun_prop] lemma continuous_apply (x : α) : Continuous fun C : Channel α β => C x :=
  continuous_iff.mp continuous_id x

/-- Independent output. -/
def blank : Channel α β := ⟨fun _ => unif β, bind_const ..⟩

instance : Nonempty (Channel α β) := ⟨blank⟩

@[simp] lemma blank_apply (x : α) : (blank : Channel α β) x = unif β := rfl

/-- Product channel. -/
def prod (C : Channel α β) (D : Channel γ δ) : Channel (α × γ) (β × δ) where
  kernel x := (C x.1).prod (D x.2)
  balance := by
    ext y
    rw [unif_prod, unif_prod, ← C.balance, ← D.balance]
    simp only [bind_apply, prod_apply]
    exact expect_mul_prod _ _ (fun a => C a y.1) (fun b => D b y.2)

@[simp] lemma prod_apply (C : Channel α β) (D : Channel γ δ) (x) :
    C.prod D x = (C x.1).prod (D x.2) := rfl

/-- Relabel input and output, both actively. -/
def relabel (C : Channel α β) (e : α ≃ γ) (f : β ≃ δ) : Channel γ δ where
  kernel x := (C (e.symm x)).map f
  balance := by
    rw [← map_unif_equiv e, bind_map]
    simp only [Equiv.symm_apply_apply]
    rw [← map_bind, C.balance, map_unif_equiv]

@[simp] lemma relabel_apply (C : Channel α β) (e : α ≃ γ) (f : β ≃ δ) (x) :
    C.relabel e f x = (C (e.symm x)).map f := rfl

/-- Deterministic channel. -/
def det (p : Piece (ofFinite α) (ofFinite β)) : Channel α β :=
  ⟨fun x => single (p x), p.map_unif⟩

@[simp] lemma det_apply (p : Piece (ofFinite α) (ofFinite β)) (x) :
    det p x = single (p x) := rfl

/-- Same input and output. -/
def noiseless : Channel α α := ⟨single, bind_single _⟩

@[simp] lemma noiseless_apply (x : α) : noiseless x = single x := rfl

/-- Coupling of two channels over a common input. -/
structure Coupling (C : Channel α β) (D : Channel α γ) where
  kernel : α → FinLaw (β × γ)
  fst x : (kernel x).map Prod.fst = C x
  snd x : (kernel x).map Prod.snd = D x

/-- Output joint law. -/
def Coupling.out {C : Channel α β} {D : Channel α γ} (c : Coupling C D) : FinLaw (β × γ) :=
  (unif α).bind c.kernel

section

variable {A : Type} [AddCommGroup A] [Finite A]

/-- Additive noise. -/
def additive (p : FinLaw A) : Channel A A where
  kernel x := p.map (x + ·)
  balance := by
    apply ext_expect
    intro f
    simp only [expect_bind, expect_map]
    rw [expect_comm]
    apply (p.expect_congr (g := fun _ => (unif A).expect f) ?_).trans (expect_const ..)
    intro y _
    exact (expect_map _ (Equiv.addRight y) _).symm.trans
      (congrArg (fun q => q.expect f) (map_unif_equiv _))

@[simp] lemma additive_apply (p : FinLaw A) (x : A) :
    additive p x = p.map (x + ·) := rfl

lemma additive_mass (p : FinLaw A) (x y : A) : additive p x y = p (y - x) := by
  simpa [sub_eq_neg_add] using map_equiv_apply p (Equiv.addLeft x) y

@[fun_prop] lemma continuous_additive : Continuous (additive (A := A)) :=
  continuous_iff.mpr fun _ => continuous_map continuous_id _

lemma additive_single_zero : additive (single (0 : A)) = noiseless :=
  ext fun _ => by simp

lemma additive_unif : additive (unif A) = blank :=
  ext fun x => map_unif_equiv (Equiv.addLeft x)

lemma additive_prod {B : Type} [AddCommGroup B] [Finite B]
    (p : FinLaw A) (q : FinLaw B) :
    additive (p.prod q) = (additive p).prod (additive q) :=
  ext fun x => map_prod _ _ (x.1 + ·) (x.2 + ·)

end

/-- Assignment of a state to each channel. -/
abbrev Family (G : Geo finiteKit) :=
  ∀ {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β],
    Channel α β → State G (ofFinite α)

structure Laws (G : Geo finiteKit) (s : Family G) : Prop where
  relabel {α β γ δ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
      [Finite γ] [Nonempty γ] [Finite δ] [Nonempty δ]
      (C : Channel α β) (e : α ≃ γ) (f : β ≃ δ) :
    s (C.relabel e f) = push (B := ofFinite γ) ⟨e, trivial⟩ (s C)
  prod {α β γ δ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
      [Finite γ] [Nonempty γ] [Finite δ] [Nonempty δ]
      (C : Channel α β) (D : Channel γ δ) :
    s (C.prod D) = s C ⊗ₑ s D
  det {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
      (p : Piece (ofFinite α) (ofFinite β)) :
    s (Channel.det p) = tag G p
  stable {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
      {Z} (h : Stable (G := G) Z) (C : Channel α β) :
    s C ∈ Z _
  dist_zero {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
      (C : Channel α β) :
    dist (s C) 0 ≤ √(rate G (ofFinite β))
  continuous {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] :
    Continuous fun C : Channel α β => s C
  coupling {α β γ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
      [Finite γ] [Nonempty γ] {w} (h : HasRate G w)
      {C : Channel α β} {D : Channel α γ} (c : Coupling C D) :
    dist (s C) (s D) ≤ √(w * c.out.condEntropy Prod.fst Prod.snd)
                     + √(w * c.out.condEntropy Prod.snd Prod.fst)
  tv {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
      {w} (h : HasRate G w) (C D : Channel α β) :
    dist (s C) (s D) ≤ 2 * √(w * (4 * √(C.tv D) + C.tv D * Real.log (Nat.card β)))

/-- Channel state on input. -/
def state (G : Geo finiteKit) (C : Channel α β) : State G (ofFinite α) :=
  Classical.epsilon (Laws G) C

end Channel

/-- Channel package. -/
class Channels : Prop where
  laws {G} (hG : Physical G) : Channel.Laws G (Channel.state G)

namespace Channel

export Channels (laws)

end Channel

end OAI.NumberTheory.Langlands.Noise
