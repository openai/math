module

public import OAI.NumberTheory.Langlands.Donor
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.Algebra.Langlands.AlgPerm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TurnConfig

/-!
# Packet motion conventions

Paper 5. Shared notation for tuple Frobenius motions, lag of high
motions, projection to the splitting Galois group, and stabilization
of labels by motions.

For high-only folds unrolling by powers of donor Frobenius the motion
lag agrees with `Lists.highLag`; stabilization = turned letters
unchanged. In particular stabilization here requires *each* leg be
restored, not just balance of a distribution.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

namespace Donor

variable [Evaluators K] {B : Type} (d : Donor K)

/-- Tuple of powers of donor Frobenius. -/
def frobs (k : B → ℤ) : B → TimeGroup K := fun i ↦ d.F ^ k i

@[simp] lemma frobs_apply (k : B → ℤ) (i : B) : d.frobs k i = d.F ^ k i := rfl

@[simp] lemma frobs_zero : d.frobs (0 : B → ℤ) = 1 := by funext i; simp

lemma frobs_add (k l : B → ℤ) : d.frobs (k + l) = d.frobs k * d.frobs l := by
  funext i
  simp [zpow_add]

lemma frobs_neg (k : B → ℤ) : d.frobs (-k) = (d.frobs k)⁻¹ := by funext i; simp

end Donor

namespace ArithmeticShtukas.Config

open Algebra.Langlands LatticeModifications

variable (g : Config F)

/-- Restriction to the splitting field. -/
def frob : TimeGroup K →ₜ* g.split.G :=
  ContinuousMonoidHom.comp ⟨g.split.proj, g.split.continuous_proj⟩ (TimeGroup.gal K)

/-- Action on the set of labels. -/
def perm : TimeGroup K →* Equiv.Perm g.Emb :=
  (algPerm F).comp g.frob.toMonoidHom

lemma perm_apply (x : TimeGroup K) : g.perm x = algPerm F (g.frob x) := rfl

lemma perm_eventually {I : Type*} {l : Filter I} {a : I → TimeGroup K} {x}
    (h : Tendsto a l (𝓝 x)) :
    ∀ᶠ i in l, g.perm (a i) = g.perm x := by
  have h' := ((g.frob.continuous.tendsto x).comp h)
  rw [nhds_discrete, tendsto_pure] at h'
  exact h'.mono fun _ hi ↦ congrArg (algPerm F) hi

/-- Restores each high leg. -/
def Fixes (a : g.d.High → TimeGroup K) : Prop :=
  ∀ i, g.perm (a i) (g.d.highLetter i).factor = (g.d.highLetter i).factor

/-- Restores each high leg; packet motions. -/
def Stabilizes (s : Stage g.d.N) (a : s.Packet → TimeGroup K) : Prop :=
  g.Fixes (a ∘ s.pack)

section Lag

/-- Leg-wise lag of high motions. -/
def highLag (a : g.d.High → TimeGroup K) : g.d.Leg → ℝ :=
  g.d.highOnly fun i ↦ (a i).1.toAdd

/-- Leg-wise lag of packet motions. -/
def lag (s : Stage g.d.N) (a : s.Packet → TimeGroup K) : g.d.Leg → ℝ :=
  g.highLag (a ∘ s.pack)

-- lag formulae themselves require no GalCompact.
omit [GalCompact K]

variable (s : Stage g.d.N)

section
omit [TopologicalSpace K] [Group K]

@[simp] lemma lag_inl (a : s.Packet → TimeGroup K) (i) :
    g.lag s a (.inl i) = 0 := rfl
@[simp] lemma lag_inr (a : s.Packet → TimeGroup K) (i) :
    g.lag s a (.inr i) = (a (s.pack i)).1.toAdd := rfl

@[simp] lemma highLag_inl (a : g.d.High → TimeGroup K) (i) :
    g.highLag a (.inl i) = 0 := rfl
@[simp] lemma highLag_inr (a : g.d.High → TimeGroup K) (i) :
    g.highLag a (.inr i) = (a i).1.toAdd := rfl

end

section
omit [TopologicalSpace K]

@[simp] lemma highLag_one : g.highLag (K := K) 1 = 0 := by
  funext i
  cases i <;> simp

lemma highLag_mul (a b : g.d.High → TimeGroup K) :
    g.highLag (a * b) = g.highLag a + g.highLag b := by
  funext i
  cases i <;> simp

lemma highLag_inv (a : g.d.High → TimeGroup K) :
    g.highLag a⁻¹ = -g.highLag a := by
  funext i
  cases i <;> simp

@[simp] lemma lag_one : g.lag (K := K) s 1 = 0 := g.highLag_one

lemma lag_mul (a b : s.Packet → TimeGroup K) :
    g.lag s (a * b) = g.lag s a + g.lag s b :=
  g.highLag_mul (a ∘ s.pack) (b ∘ s.pack)

lemma lag_inv (a : s.Packet → TimeGroup K) : g.lag s a⁻¹ = -g.lag s a :=
  g.highLag_inv (a ∘ s.pack)

end

omit [Group K]

lemma continuous_highLag :
    Continuous (g.highLag (K := K)) := by
  apply continuous_pi
  rintro (i|i) <;> simp <;> fun_prop

lemma continuous_lag :
    Continuous (g.lag (K := K) s) := by
  apply continuous_pi
  rintro (i|i) <;> simp <;> fun_prop

end Lag

section Fix

variable {g} {s : Stage g.d.N}
variable {a b : g.d.High → TimeGroup K}

@[simp] lemma Fixes.one : g.Fixes (K := K) 1 := fun i ↦ by simp

lemma Fixes.mul (ha : g.Fixes a) (hb : g.Fixes b) : g.Fixes (a * b) := fun i ↦ by
  rw [Pi.mul_apply, map_mul, Equiv.Perm.mul_apply, hb i, ha i]

lemma Fixes.inv (ha : g.Fixes a) : g.Fixes a⁻¹ := fun i ↦ by
  rw [Pi.inv_apply, map_inv, Equiv.Perm.inv_eq_iff_eq]
  exact (ha i).symm

variable {p q : s.Packet → TimeGroup K}

@[simp] lemma Stabilizes.one : g.Stabilizes (K := K) s 1 := Fixes.one

lemma Stabilizes.mul (hp : g.Stabilizes s p) (hq : g.Stabilizes s q) :
    g.Stabilizes s (p * q) :=
  Fixes.mul hp hq

lemma Stabilizes.inv (hp : g.Stabilizes s p) : g.Stabilizes s p⁻¹ := Fixes.inv hp

end Fix

section Donor

variable [Evaluators K] (d : Donor K)

lemma highLag_frobs (k : g.d.High → ℤ) :
    g.highLag (d.frobs k) = g.d.highLag d.p k := by
  funext i
  cases i <;> simp [Lists.highLag, Lists.highFold, Lists.highOnly, Fold.lag, d.time]

lemma lag_frobs (s : Stage g.d.N) (k : s.Packet → ℤ) :
    g.lag s (d.frobs k) = g.d.highLag d.p (k ∘ s.pack) :=
  g.highLag_frobs d (k ∘ s.pack)

lemma fixes_frobs_iff (k : g.d.High → ℤ) :
    g.Fixes (d.frobs k) ↔
      g.d.turned (g.perm d.F) (g.d.highFold k).turn = g.d.letter := by
  simp [Fixes, funext_iff, Lists.turned, Lists.highFold, Lists.highOnly,
    Letter.ext_iff, map_zpow]

end Donor

section

variable {I : Type*} {l : Filter I}

lemma fixes_eventually {a : I → g.d.High → TimeGroup K} {x} (h : Tendsto a l (𝓝 x)) :
    ∀ᶠ i in l, g.Fixes (a i) ↔ g.Fixes x := by
  have h' : ∀ᶠ i in l, ∀ j, g.perm (a i j) = g.perm (x j) :=
    eventually_all.mpr fun j ↦ g.perm_eventually (tendsto_pi_nhds.mp h j)
  exact h'.mono fun i hi ↦ by simp only [Fixes, hi]

lemma stabilizes_eventually (s : Stage g.d.N)
    {a : I → s.Packet → TimeGroup K} {x} (h : Tendsto a l (𝓝 x)) :
    ∀ᶠ i in l, g.Stabilizes s (a i) ↔ g.Stabilizes s x := by
  refine g.fixes_eventually (a := fun i ↦ a i ∘ s.pack) (x := x ∘ s.pack) ?_
  exact tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp h (s.pack j)

end

/-- Compact chamber condition per color in a generic system. -/
def Packet (s : Stage g.d.N) {I : Type*} (l : Filter I) (x : I → g.clock.Color) : Prop :=
  ∃ t, Tendsto x l (𝓝 t) ∧ g.d.Packets g.clock s.pack t

variable {g}

lemma Packet.congr {s : Stage g.d.N} {I : Type*} {l : Filter I} {x y : I → g.clock.Color}
    (h : g.Packet s l x) (e : x =ᶠ[l] y) : g.Packet s l y := by
  obtain ⟨t, ht, p⟩ := h
  exact ⟨t, ht.congr' e, p⟩

end ArithmeticShtukas.Config

end OAI.NumberTheory.Langlands
