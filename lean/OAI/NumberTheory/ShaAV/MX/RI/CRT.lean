module
public import OAI.NumberTheory.ShaAV.MX.RI.Matrix
public import OAI.NumberTheory.ShaAV.MX.RI.Approx
import OAI.NumberTheory.ShaAV.MX.RI.Specialize

/-!
# Global specialization

At finitely many local places and for a common finite menu of
determinants, specialize a matrix of parameters to keep all
determinants locally large (absolute value at least one). The
parameters themselves are global in the field of definition,
integral, and the cost per parameter is bounded by a constant
depending only on the field and set of primes.

We proceed one parameter at a time, maintaining a separate integral
witness matrix for each local requirement, agreeing with all
parameters already fixed. By the local lemma we can choose a residue
that works at each place for all menu items. Use CRT immediately for
that parameter and update the witnesses.
-/

namespace SAV.MX.RI

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

variable {K : Amb} [NumberField K] {P : Set Nat.Primes}

/-- Places at which to approximate: one representative per place
above each of the specified primes. -/
public structure Spot (K : Amb) [NumberField K] (P : Set Nat.Primes) where
  p : Nat.Primes
  mem : p ∈ P
  v : Pad p
  rep : IsRep K v

public abbrev Spot.w (s : Spot K P) : World := .fin s.v

/-- Cost for simultaneous congruences at the representative places. -/
@[expose] public def Price (K : Amb) [NumberField K] (P : Set Nat.Primes) (a : ℝ) : Prop :=
  ∀ r : Spot K P → ℂ, (∀ s, r s ∈ K ∧ s.w.v (r s) ≤ 1) →
    ∃ x, Short K ∅ a x ∧ ∀ s : Spot K P, s.w.v (x-r s) < 1

public lemma price_exists (K : Amb) [NumberField K] (hP : P.Finite) :
    ∃ a : ℝ, 0 ≤ a ∧ Price K P a := by
  classical
  obtain ⟨a,ha,h⟩ := approx_residue K hP
  refine ⟨a,ha,fun r hr ↦ ?_⟩
  let f (p : Nat.Primes) (v : Pad p) :=
    if hv : p ∈ P ∧ IsRep K v then r ⟨p,hv.1,v,hv.2⟩ else 0
  have hf p (v : Pad p) : f p v ∈ K ∧ (World.fin v).v (f p v) ≤ 1 := by
    unfold f
    split
    · exact hr _
    · simp
  obtain ⟨x,hx,hv⟩ := h f (fun p _ ↦ hf p)
  refine ⟨x,hx,fun s ↦ ?_⟩
  have he : f s.p s.v = r s := dif_pos ⟨s.mem,s.rep⟩
  rw [← he]
  exact hv s.p s.mem s.v s.rep

/-- There are more than `m` available residues at each spot. -/
@[expose] public def Wide (K : Amb) [NumberField K] (P : Set Nat.Primes) (m : ℕ) : Prop :=
  ∀ s : Spot K P, ∃ r : Finset ℂ, m < r.card ∧
    (∀ x ∈ r, x ∈ K ∧ s.w.v x ≤ 1) ∧
    ∀ x ∈ r, ∀ y ∈ r, x ≠ y → s.w.v (x-y) = 1

variable {a : ℝ} {ι κ τ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [Fintype τ]
    (T : τ → Matrix ι ι ℂ) (H : τ → Matrix ι κ ℂ)

private def Works (s : Spot K P) (t : τ) (Z : Matrix κ ι ℂ) : Prop :=
  IntAt s.w Z ∧ 1 ≤ s.w.v (T t + H t * Z).det

private lemma step [DecidableEq κ] (hp : Price K P a) (hw : Wide K P (Fintype.card τ))
    (Z : Spot K P → τ → Matrix κ ι ℂ)
    (hZ : ∀ s t, Works T H s t (Z s t))
    (k : κ) (i : ι) :
    ∃ x, Short K ∅ a x ∧ ∀ s t, Works T H s t (put (Z s t) k i x) := by
  have loc (s : Spot K P) :
      ∃ r, (r ∈ K ∧ s.w.v r ≤ 1) ∧ ∀ t x, s.w.v x ≤ 1 → s.w.v (x-r) < 1 →
        1 ≤ s.w.v (T t + H t * put (Z s t) k i x).det := by
    obtain ⟨R,hc,hR,hd⟩ := hw s
    obtain ⟨r,hr,h⟩ := specialize_entry R hc hd T H (Z s) (hZ s) k i
    exact ⟨r,hR r hr,h⟩
  choose r hr h using loc
  obtain ⟨x,hx,hxr⟩ := hp r hr
  refine ⟨x,hx,fun s t ↦ ?_⟩
  have hi : s.w.v x ≤ 1 := hx.integral s.v (by simp)
  refine ⟨?_,h s t x hi (hxr s)⟩
  intro k' i'
  simp only [put, Matrix.of_apply]
  split
  · exact hi
  · exact (hZ s t).1 _ _

public lemma global_specialization (hp : Price K P a) (hw : Wide K P (Fintype.card τ))
    (h : ∀ (s : Spot K P) t, ∃ Z, IntAt s.w Z ∧ 1 ≤ s.w.v (T t + H t * Z).det) :
    ∃ Z, Affordable K ∅ a Z ∧ ∀ (s : Spot K P) t, 1 ≤ s.w.v (T t + H t * Z).det := by
  classical
  have aux (u : Finset (κ × ι)) :
      ∃ M : Matrix κ ι ℂ, Affordable K ∅ a M ∧
        ∀ (s : Spot K P) t, ∃ Z, Works T H s t Z ∧ ∀ k i, (k,i) ∈ u → Z k i = M k i := by
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨0,fun _ _ ↦ Short.zero,fun s t ↦ ?_⟩
      obtain ⟨Z,hZ⟩ := h s t
      exact ⟨Z,hZ,by simp⟩
    | insert p u _ ih =>
      obtain ⟨k,i⟩ := p
      obtain ⟨M,hM,h⟩ := ih
      choose Z hZ he using h
      obtain ⟨x,hx,h⟩ := step T H hp hw Z hZ k i
      refine ⟨put M k i x,?_,fun s t ↦ ⟨_,h s t,?_⟩⟩
      · intro k' i'
        simp only [put, Matrix.of_apply]
        split
        · exact hx
        · exact hM _ _
      · intro k' i' hmem
        simp only [Finset.mem_insert, Prod.mk.injEq] at hmem
        simp only [put, Matrix.of_apply]
        split
        · rfl
        · exact he s t _ _ (hmem.resolve_left ‹_›)
  obtain ⟨M,hM,h'⟩ := aux Finset.univ
  refine ⟨M,hM,fun s t ↦ ?_⟩
  obtain ⟨Z,hZ,he⟩ := h' s t
  rw [← show Z = M from Matrix.ext fun k i ↦ he k i (Finset.mem_univ _)]
  exact hZ.2

end SAV.MX.RI
