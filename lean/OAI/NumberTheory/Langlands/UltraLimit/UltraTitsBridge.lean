module

public import OAI.NumberTheory.Langlands.UltraTits

/-!
# Concrete ultralimit versions of `XUL.TitsRep` laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UltraLimit

open Filter Topology NNReal

variable {ι : Type*} {u : Ultrafilter ι} {s : ι → ℝ≥0}
  {X : ι → Type*} [∀ i, MetricSpace (X i)] {o x y : ∀ i, X i}
  {p q : UltraLimit u s o} {ξ : ∀ i, Tits (X i)} {η : Tits (UltraLimit u s o)}

lemma titsRep_lim (h : UltraBound u s 0 ξ) :
    TitsRep ξ (titsLim u s o ξ) :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  (XUL.ultra u s o).titsRep_lim h

lemma TitsRep.speed (h : TitsRep ξ η) :
    Tendsto (fun i ↦ s i * dist (ξ i) 0) u (𝓝 (dist η 0)) :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  XUL.TitsRep.speed (L := XUL.ultra u s o) h

lemma TitsRep.busemann [∀ i, CAT0 (X i)] (h : TitsRep ξ η)
    (hx : Represents x p) (hy : Represents y q) :
    Tendsto (fun i ↦ (s i : ℝ)^2 * (ξ i).busemann (x i) (y i)) u
      (𝓝 (η.busemann p q)) :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  XUL.TitsRep.busemann (L := XUL.ultra u s o) h hx hy

lemma titsRep_of_base [CAT0 (UltraLimit u s o)] (hx : Represents x p)
    (h : ∀ t, 0 ≤ t → Represents (fun i ↦ (ξ i).ray (x i) t) (η.ray p t)) :
    TitsRep ξ η :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  XUL.titsRep_of_base (L := XUL.ultra u s o) hx h

namespace TitsRep

variable {ξ' : ∀ i, Tits (X i)} {η' : Tits (UltraLimit u s o)} (h : TitsRep ξ η)
include h

lemma bound : UltraBound u s 0 ξ := UltraBound.of_tendsto h.speed

lemma unique (h' : TitsRep ξ η') : η = η' :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  XUL.TitsRep.unique (L := XUL.ultra u s o) h h'

lemma lim_eq : titsLim u s o ξ = η := (titsRep_lim h.bound).unique h

lemma ray (hx : Represents x p) {a : ι → ℝ} {t : ℝ} (ha : Tendsto a u (𝓝 t)) :
    Represents (fun i ↦ (ξ i).ray (x i) (a i)) (η.ray p t) :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  XUL.TitsRep.ray (L := XUL.ultra u s o) h hx ha

lemma dist_le (h' : TitsRep ξ' η') {d : ℝ}
    (hd : Tendsto (fun i ↦ s i * dist (ξ i) (ξ' i)) u (𝓝 d)) : dist η η' ≤ d :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  XUL.TitsRep.dist_le (L := XUL.ultra u s o) h h' hd

lemma pairing_ge (h' : TitsRep ξ' η') {a : ℝ}
    (ha : Tendsto (fun i ↦ (s i : ℝ)^2 * pairing (ξ i) (ξ' i)) u (𝓝 a)) : a ≤ pairing η η' :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  XUL.TitsRep.pairing_ge (L := XUL.ultra u s o) h h' ha

end TitsRep

end OAI.NumberTheory.Langlands.UltraLimit
