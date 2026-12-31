module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Tree
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState

/-!
# Infinitesimal rotations: finite markets

An interface for U12.2 using affine pricing formulas.
Cluster set `Fin n`, prescribed states within each cluster index the whole
group (with repetitions), prices all one at the center there. A market law
asks for gauges taking these states to endpoint states, obeying all the
pricing formulas, preserving all prices and readings in expectation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local irreducible] Kernel.score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {K : Kernel D G} {E : Experiments D} {n : ℕ}

/-- Vertex set. -/
abbrev Vtx (G : Type) (n : ℕ) := Fin n × G × ℕ

abbrev States (G : Type) (n : ℕ) := Vtx G n → G

def seat : States G n := fun i => i.2.1

variable (D G n) in
/-- Reading label. Internal scores, and across clusters also far-right scores. -/
structure Tag where
  i : Vtx G n
  j : Vtx G n
  ne : i ≠ j
  f : D → ℝ
  test : NTest (allowed 1 1) f
  far : i.1 ≠ j.1 → ∀ a ∈ tsupport f, 8 ≤ scale a

variable (D G n) in
/-- Public price and score record. -/
abbrev Tape := (Fin n → ℝ) × (Tag D G n → ℝ)

variable (K) in
def tape (p : Fin n → ℝ) (x : States G n) : Tape D G n :=
  (p, fun k => K.score (p k.i.1) (p k.j.1) k.f (x k.i) (x k.j))

abbrev Gauges (G : Type) (n : ℕ) := Fin n → Slot G

variable (K) in
def screen (g : Gauges G n) : Tape D G n :=
  tape K (fun i => price (g i)) (fun j => (g j.1).2 * seat j)

/-- Formulas usable for pricing at cluster `i`. Scalar argument is the
setting (-1 left, 0 center, 1 right). -/
inductive Allowed (i : Fin n) : (ℝ → Tape D G n → ℝ) → Prop
  | affine (a b : ℝ) : Allowed i (fun s _ => a + b * s)
  | price (a : ℝ) (j : Fin n) : j < i → Allowed i (fun _ t => a * t.1 j)
  | score (a : ℝ) (k : Tag D G n) : k.i.1 < i → k.j.1 < i → Allowed i (fun _ t => a * t.2 k)
  | add {F H} : Allowed i F → Allowed i H → Allowed i (fun s t => F s t + H s t)

variable (K) in
structure Rule (i : Fin n) where
  ask : ℝ → Tape D G n → ℝ
  allowed : Allowed i ask
  safe (s) (hs : |s| ≤ 1) (p : Fin n → ℝ) (hp : ∀ j, p j ∈ band) (x : States G n) :
    ask s (tape K p x) ∈ Ioo (1/2) 2
  center : ask 0 (tape K 1 seat) = 1

def Consistent (r : ∀ i : Fin n, Rule K i) (ref : Fin n) (g : Gauges G n) : Prop :=
  (g ref).2 = 1 ∧ ∃ s, |s| = 1 ∧ ∀ i, price (g i) = (r i).ask s (screen K g)

structure Market (r : ∀ i : Fin n, Rule K i) (ref : Fin n) (m : Mean (Gauges G n)) : Prop where
  obey : ∀ g ∈ m.support, Consistent r ref g
  prices (i) : m.expect (fun g => price (g i)) = 1
  readings (k) : m.expect (fun g => (screen K g).2 k) = (tape K 1 seat).2 k

variable (K) in
def Markets : Prop :=
  ∀ {n} (r : ∀ i : Fin n, Rule K i) (ref : Fin n), ∃ m, Market r ref m

section
variable {i : Fin n}

omit [Group G] [TopologicalSpace G]

lemma Allowed.const (a : ℝ) : Allowed i (fun _ (_ : Tape D G n) => a) := by
  simpa using Allowed.affine (i := i) (D := D) (G := G) a 0

lemma Allowed.sum {ι : Type} {F : ι → ℝ → Tape D G n → ℝ}
    (t : Finset ι) (h : ∀ j ∈ t, Allowed i (F j)) :
    Allowed i (fun s d => ∑ j ∈ t, F j s d) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert a t ne ih =>
    simp only [Finset.sum_insert ne]
    exact .add (h a (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end

lemma band_right {p q a : ℝ} (hp : p ∈ band) (hq : q ∈ band) (h : 8 ≤ a) :
    p < a * q :=
  hp.2.trans_lt ((show (2:ℝ) < 8*(1/2) by norm_num).trans_le
    (mul_le_mul h hq.1 (by norm_num) (by linarith)))

lemma far_test {f : D → ℝ} (hf : NTest (allowed 1 1) f)
    (hf' : ∀ a ∈ tsupport f, 8 ≤ scale a) {p q : ℝ} (hp : p ∈ band) (hq : q ∈ band) :
    NTest (allowed p q) f :=
  ⟨⟨hf.continuous, hf.hasCompactSupport,
    fun a ha => .inr (band_right hp hq (hf' a ha)).ne⟩, hf.nonneg⟩

omit [Group G] [TopologicalSpace G] in
lemma Tag.valid (k : Tag D G n) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ band) :
    NTest (allowed (p k.i.1) (p k.j.1)) k.f := by
  by_cases e : k.i.1 = k.j.1
  · have h : allowed (D := D) (p k.j.1) (p k.j.1) = allowed 1 1 := by
      ext a
      have l : p k.j.1 = scale a * p k.j.1 ↔ 1 = scale a := by
        simpa using (mul_left_inj' (band_pos (hp k.j.1)).ne' :
          1 * p k.j.1 = scale a * p k.j.1 ↔ 1 = scale a)
      simp [allowed, l]
    rw [e, h]; exact k.test
  · exact far_test k.test (k.far e) (hp _) (hp _)

variable [IsTopologicalGroup G] [CompactSpace G]
variable (H : K.Presents E)
include H

lemma tape_cont {T : Type} [TopologicalSpace T] {p : T → Fin n → ℝ}
    (cp : Continuous p) (hp : ∀ t i, p t i ∈ band) {x : T → States G n} (cx : Continuous x) :
    Continuous (fun t => tape K (p t) (x t)) := by
  refine cp.prodMk (continuous_pi fun k => continuous_iff_continuousAt.mpr fun t => ?_)
  have c : Continuous (fun t => ((p t k.i.1, p t k.j.1), x t k.i, x t k.j)) := by fun_prop
  exact (H.continuous (band_pos (hp t _)) (band_pos (hp t _))
    (k.valid (hp t)) _ _).tendsto.comp c.continuousAt

lemma screen_cont : Continuous (screen (n := n) K) :=
  tape_cont H (continuous_pi fun i => price_cont.comp (continuous_apply i))
    (fun _ _ => price_band _) (continuous_pi fun i =>
      (continuous_apply i.1).snd.mul continuous_const)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor
