module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Performance

/-!
# Serving gigs from scores and fairs
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Score

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {v : I → Venue l y} {Z : Finset ℕ} {M : Type*} {K : Type*} {L : K → Type*}
  [∀ k, Lattice (L k)] [∀ k, Ranked (L k)]
  [∀ k, Lowers (L k)] [∀ k, OrderBot (L k)] [∀ k, RankCC (L k)]
  {s : Score v Z M K L}

theorem Served.perform [Finite K] (lib : s.Served)
    {cone} (gc : Crystal.GoodCone cone)
    (common : ∀ n B m, s.band n B m → B.cone = cone) :
    ∃ e site n w, Performance s e site n w ∧ e.cone = cone := by
  obtain ⟨_, hl, a, b⟩ := lib
  obtain ⟨e, site, n, w, p, c⟩ := a.perform b gc fun _ _ _ h => common _ _ _ (hl _ _ _ h)
  exact ⟨e, site, n, w,
    ⟨p.framed, p.budget, fun _ _ => hl _ _ _ (p.band ..), p.deep, p.support, p.detect⟩, c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Harvest.Score

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice

open CategoryTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {Z : Finset ℕ}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {r : Station I l y} {v : Viewport U} {O : BoxOffice C r v}
  {M : Type*}


open Harvest Filter
open scoped _root_.Topology

variable {strip : ℕ → Stand r.v Z → Prop} {active : M → ℝ} {pic : O.Still M} {q : Cue M}

theorem sings_of {E : Era r.v Z (ℕ × ℕ)} {site : ∀ j, E.depot.racks j → M} {n w}
    {H : ℝ} {K : Type} {A : K → Badges} {f : K → M → ℝ} {a : K → ℝ}
    {hv : ∀ k, O.valid (A k)}
    (p : Performance (O.score strip active pic q H A f a hv) E site n w)
    (h : 0 < H) (k : K) (hap : 0 ≤ a k) :
    O.Sings E Harvest.Frame active pic H site (A k) (f k) (a k) := by
  intro hv' t ht
  let s := O.score strip active pic q H A f a hv
  have eq (b : ℝ) (j : ℕ × ℕ) (t' : ℝ) :
      receipts (O.rectangles E 1 _ hv') t j t' (H + t' * b) = chord s E site k j t' b := by
    simp only [receipts, ht]
    rfl
  refine ⟨⟨h, (p.support k).mono fun t' h => ?_⟩, hap, fun b hb => ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [h] with j hj
    have eq' := eq 0 j t'
    rw [mul_zero, add_zero] at eq'
    rw [eq']
    exact (gap_eq_zero.mpr hj).symm
  · simp_rw [eq]
    exact p.detect k b hb

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {T : Set Crystal.Tolerance} {ok : Badges → Prop}

theorem Scores.gig [U.CI] {times} (s : O.Scores strip active pic q times) (sound : q.Sound ok)
    (range : ∀ x, active x ∈ Set.Icc 0 1) (valid : ∀ A, ok A → O.valid A)
    {cone} (gc : Crystal.GoodCone cone) (common : ∀ n B, strip n B → B.cone = cone)
    (fair : ∀ (E : Era r.v Z (ℕ × ℕ)) (n : ℕ → ℕ) (w : ℝ), E.Framed Harvest.Frame w →
      E.cone = cone → (∀ j i, strip (n j.1) ((E.batch j).stand i)) →
      (∀ (j : ℕ) (G ε : ℝ), 0 < ε → ∀ᶠ l in atTop,
        G ≤ E.R (j,l) ∧ ∀ i z, ‖(((E.batch (j,l)).stand i).atSlot z).base‖ ≤ ε * E.R (j,l)) →
      Nonempty (O.Fair E Harvest.Frame w 1 T ok)) :
    O.Gig Z T ok active pic q times where
  sound := sound
  active_range := range
  valid := valid _
  book H h ht K _ A f a plays := by
    obtain ⟨E, site, n, w, p, eq⟩ := (s H h ht K A f a
      (fun k => valid _ (sound.ok_of (plays k))) plays).perform gc
        (fun _ _ _ b => common _ _ b.1)
    exact ⟨_, _, E, w, site, p.framed.nonneg, p.budget,
      fair _ _ _ p.framed eq (fun _ _ => (p.band ..).1) p.deep,
      fun _ _ => (p.band ..).2, fun k => sings_of p h k (sound.pos (plays k)).le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
