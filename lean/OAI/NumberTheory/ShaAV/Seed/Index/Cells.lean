module

public import OAI.NumberTheory.ShaAV.Seed.Index.Linear
public import OAI.NumberTheory.ShaAV.Seed.Index.Range

/-!
# Closed cells in a matroid stratification

Sample columns depending on a point `x` in a nonempty closed set `S`.
Choose an inclusion-minimal independence pattern (`signature`) exhibited
by this family. Its locus `Z` is closed, cut out inside `S` by vanishing
of minors, and the pivot-normalized column coordinates are regular functions
on `Z`. In particular they have finite joint range: only finitely many spaces
of column relations occur on `Z`. This gives a criterion for `Z` itself to be
finite of polynomially bounded size.

Here "regular" and "closed" are all quantitative, in terms of degrees of
charts or equations for the given projective embedding. We assume a
corresponding degree bound for minors (up to nonvanishing local scales
independent of the chosen columns).
-/

@[expose] public section
noncomputable section
namespace SAV.Index

open Module

variable (X : PV) {ι δ V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]
variable (b : Basis ι ℂ V) (ev : X → V →ₗ[ℂ] δ → ℂ)

/-- Projectively scaled minors of each sample belong to forms of bounded degree. -/
def LowDegree (ι : Type*) (D : ℕ) : Prop :=
  ∀ (I : Set ι) [Fintype I] [DecidableEq I] (s : I → δ) (x : X),
    ∃ d ≤ D, ∃ w : X → ℂ, w x ≠ 0 ∧
      ∀ v : I → V, (fun y => w y * minor (ev y) s v) ∈ X.forms d

variable {X b ev} {D m : ℕ} {S : Set X} {σ : Set (Set ι)}

/-- Vanishing of the excess minors cuts out an exact signature locus if the
signature is inclusion-minimal. -/
lemma cut_signature (hS : Cut X S D) (hdeg : LowDegree X ev ι D)
    (hmin : Minimal (· ∈ (signature b ∘ ev) '' S) σ) :
    Cut X {x ∈ S | signature b (ev x) = σ} D := by
  classical
  intro x hx
  by_cases hx' : x ∈ S
  · have hn : ¬ signature b (ev x) ⊆ σ :=
      fun h => hx ⟨hx', h.antisymm (hmin.2 ⟨x, hx', rfl⟩ h)⟩
    obtain ⟨I, hI, hI'⟩ := Set.not_subset.mp hn
    letI := Fintype.ofFinite I
    obtain ⟨s, hs⟩ := (mem_signature b).mp hI
    obtain ⟨d, hd, w, hw, hw'⟩ := hdeg I s x
    refine ⟨d, hd, _, hw' (I.restrict b), mul_ne_zero hw hs, ?_⟩
    rintro y ⟨-, rfl⟩
    refine mul_eq_zero_of_right _ ?_
    exact not_ne_iff.mp fun h => hI' ((mem_signature b).mpr ⟨s, h⟩)
  · obtain ⟨d, hd, f, hf, hn, he⟩ := hS x hx'
    exact ⟨d, hd, f, hf, hn, fun y hy => he y hy.1⟩

/-- On a projective locus of constant signature, only finitely many spaces of
relations occur among the columns. -/
lemma finite_kernels (hm : Spans X D m) (hdeg : LowDegree X ev ι D)
    (hS : Cut X S D) (hne : S.Nonempty)
    (he : ∀ x ∈ S, signature b (ev x) = σ) :
    ((fun x => {v | ev x v = 0}) '' S).Finite := by
  classical
  have : σ.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [← he x hx]
    exact ⟨∅, linearIndepOn_empty _ _⟩
  obtain ⟨I, hI⟩ := (Set.toFinite σ).exists_maximal this
  have max (x : S) : Maximal (· ∈ signature b (ev x)) I := he x x.2 ▸ hI
  letI := Fintype.ofFinite I
  choose q hq hq' using fun (x : S) v => exists_coeff b (max x) v
  let Q (x : S) (i : V × I) := q x i.1 i.2
  have charts (i) : Charted X D (fun x => Q x i) := by
    intro x
    obtain ⟨s, hs⟩ := (mem_signature b).mp (max x).1
    obtain ⟨d, hd, w, hw, hw'⟩ := hdeg I s x
    refine ⟨d, hd, _, hw' _, mul_ne_zero hw hs, _,
      hw' (Function.update (I.restrict b) i.2 i.1), fun y => ?_⟩
    rw [minor_update s (v := I.restrict b) (hq y i.1), mul_left_comm]
  let ker (p : V × I → ℂ) : Set V := {v | (fun i => p (v, i)) = 0}
  apply ((finite_range hm hS Q charts).1.image ker).subset
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Q ⟨x, hx⟩, Set.mem_range_self _, Set.ext (hq' ⟨x, hx⟩)⟩

/-- If the relation space determines the point up to finite ambiguity,
one signature stratum is finite and nonempty, of controlled size. -/
lemma exists_small_cell (b : Basis ι ℂ V) (hm : Spans X D m)
    (hdeg : LowDegree X ev ι D) (hS : Cut X S D) (hne : S.Nonempty)
    (hf : ∀ x, {y | ∀ v, ev y v = 0 ↔ ev x v = 0}.Finite) :
    ∃ σ, let Z := {x ∈ S | signature b (ev x) = σ}
      Z.Nonempty ∧ Z.Finite ∧ Z.ncard ≤ finrank ℂ (X.forms m) := by
  obtain ⟨σ, hσ⟩ := (Set.toFinite _).exists_minimal (hne.image (signature b ∘ ev))
  refine ⟨σ, ?_⟩
  intro Z
  have cut : Cut X Z D := cut_signature hS hdeg hσ
  have ne : Z.Nonempty := hσ.1
  have fin : Z.Finite := by
    apply Set.Finite.of_finite_fibers _ (finite_kernels hm hdeg cut ne (fun _ hx => hx.2))
    rintro _ ⟨x, -, rfl⟩
    exact (hf x).subset fun _ hy => Set.ext_iff.mp hy.2
  exact ⟨ne, fin, ncard_le hm cut fin⟩

end SAV.Index
