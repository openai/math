module

public import OAI.NumberTheory.Langlands.RegisterStripe
public import OAI.NumberTheory.Langlands.Tile.Erase
public import OAI.NumberTheory.Langlands.Tile.Peek
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0ParallelSet

/-!
# Tile frames on a register

Low erasure points (`x`), high peek points (`y`), and endpoints `pref`/`prefNeg`.
Support and frame bounds apply when the corresponding vectors form a
frame on words.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Panel.Session.Register

open ArithmeticGeometry.Langlands Geometry.Langlands LinearAlgebra.Langlands

open _root_.Filter

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type}
  [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {S : Session U Ω}
  {R κ : τ → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
  [∀ i, Finite (κ i)] {ι : Type} [Fintype ι]
  (r : Register S (fun i => κ i → ι → R i))
  {δ : τ → Type} [∀ i, Finite (δ i)]

section
variable {P Q : τ → Type} [∀ i, CommRing (P i)]
  [∀ i, CommRing (Q i)]
  (T : ∀ i, Tile (R i) (P i) (Q i))

def pref : S.Flag := S.book (fun i => (r.e i).put ((T i).pre (κ i) ι).point)

def prefNeg : S.Flag := S.book (fun i => (r.e i).put ((T i).pre (κ i) ι).negPoint)

def x (L : S.Layouts δ) (c : ∀ i, δ i → ι → R i) : S.Flag :=
  S.eval L (fun i a => (r.e i).put ((T i).erase (κ i) (c i a)).negPoint)

def y [∀ i, Finite (Q i)] (L : S.Layouts δ) (c : ∀ i, δ i → ι → R i) : S.Flag :=
  S.eval L (fun i a => (r.e i).put ((T i).peek (κ i) (c i a)).point)

variable [API] {L : S.Layouts δ} {c : ∀ i, δ i → ι → R i}

theorem ends_pref : FlagEnds r.full r.neg (r.pref T) (r.prefNeg T) :=
  r.ends _

theorem parallel_x (h : S.Clean L) : ConeParallel r.full r.neg (r.x T L c) :=
  r.eval_parallel h r.calm_negPoint

theorem parallel_y [∀ i, Finite (Q i)] (h : S.Clean L) : ConeParallel r.full r.neg (r.y T L c) :=
  r.eval_parallel h r.calm_point

theorem x_add_pref [∀ i, Finite (P i)] (h : S.Clean L)
    (hc : ∀ᶠ i in U.f, ∀ a, PrimitiveVec ((T i).top ∘ c i a)) :
    coneAdd (r.x T L c) (r.pref T) = S.eval L (fun i a =>
      (r.e i).put (((T i).preStripe (κ i) ι).coHyp ((T i).top ∘ c i a)).point) := by
  rw [pref, ← S.spec.eval_book h r.mild_point]
  exact S.eval_add h r.calm_negPoint r.calm_point r.calm_point (hc.mono fun i hi a Z =>
    (T i).erase_add_pre (((S.P i).book Z).onFactor (r.e i)) (hi a))

theorem y_add_pref [∀ i, Finite (Q i)] (h : S.Clean L)
    (hc : ∀ᶠ i in U.f, ∀ a, PrimitiveVec ((T i).tail ∘ c i a)) :
    coneAdd (r.y T L c) (r.pref T) = S.eval L (fun i a =>
      (r.e i).put (((T i).sufStripe (κ i) ι).line ((T i).tail ∘ c i a)).point) := by
  rw [pref, ← S.spec.eval_book h r.mild_point]
  exact S.eval_add h r.calm_point r.calm_point r.calm_point (hc.mono fun i hi a Z =>
    (T i).peek_add_pre (((S.P i).book Z).onFactor (r.e i)) (hi a))

theorem y_pair_pref [∀ i, Finite (Q i)] (h : S.Clean L)
    (hc : ∀ᶠ i in U.f, ∀ a, PrimitiveVec ((T i).tail ∘ c i a)) :
    pairing (r.y T L c) (r.pref T) = 0 := by
  rw [pref, ← S.spec.eval_book h r.mild_point, ← mul_zero S.mass]
  refine S.eval_pair_eq h r.calm_point r.calm_point tendsto_const_nhds
    (hc.mono fun i hi a Z => ?_)
  rw [mul_zero]
  exact (((S.P i).book Z).onFactor (r.e i)).pairing_indep ((T i).peek_indep _ (hi a))

open Topology

theorem energy_pref [Panel.BookAPI] {m : ℝ}
    (h : Tendsto (fun i => (S.P i).rate * Real.log (Nat.card (κ i → ι → P i)))
      U.f (𝓝 m)) :
    pairing (r.pref T) (r.pref T) = S.mass * m := by
  refine r.energy_point ?_
  refine h.congr' (.of_forall fun i => ?_)
  change _ = (S.P i).rate * ((T i).pre (κ i) ι).part.mass
  rw [Partn.mass, Partn.count_eq (p := ((T i).pre (κ i) ι).part) rfl
    ((T i).equipBoth (κ i) ι).left.surjective]

end

variable [API] [FrameAPI]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : τ → ℕ} {α : ι → τ → Type} [∀ j i, Finite (α j i)]
  {L : ∀ j, S.Layouts (α j)} {c : ∀ j i, α j i → ι → R i}

section
variable {Q : τ → Type} [∀ i, CommRing (Q i)]
  (T : ∀ i, Tile (R i) (Word K (n i)) (Q i))

theorem x_support (h : ∀ j, S.Clean (L j))
    (hc : ∀ j, ∀ᶠ i in U.f, ∀ a, PrimitiveVec ((T i).top ∘ c j i a))
    (hb : S.Framed κ (fun j i a => (T i).top ∘ c j i a)) :
    FrameSupport (fun j => r.x T (L j) (c j)) (r.pref T) := by
  refine r.support .col (fun i => (T i).preStripe (κ i) ι) h hb ?_ ?_
  · intro j
    simp only [StairSide.start, Tile.full_preStripe]
    exact r.x_add_pref T (h j) (hc j)
  · simp only [StairSide.finish, StairSide.start, Tile.full_preStripe]
    change coneAdd (S.book (fun i => (r.e i).put (Reading.point ⊥))) (r.pref T) = r.pref T
    simp [S.book_zero]

theorem x_bound [CompleteSpace S.Flag] (h : ∀ j, S.Clean (L j))
    (hc : ∀ j, ∀ᶠ i in U.f, ∀ a, PrimitiveVec ((T i).top ∘ c j i a))
    (hb : S.Framed κ (fun j i a => (T i).top ∘ c j i a)) :
    FrameBound (frameSum (fun j => r.x T (L j) (c j))) r.neg
      (pairing (r.pref T) (r.pref T)) :=
  (r.ends_pref T).bound (r.x_support T h hc hb) (fun j => r.parallel_x T (h j))

end

section
variable {P : τ → Type} [∀ i, CommRing (P i)]
  (T : ∀ i, Tile (R i) (P i) (Word K (n i)))

theorem y_support (h : ∀ j, S.Clean (L j))
    (hc : ∀ j, ∀ᶠ i in U.f, ∀ a, PrimitiveVec ((T i).tail ∘ c j i a))
    (hb : S.Framed κ (fun j i a => (T i).tail ∘ c j i a)) :
    FrameSupport (fun j => r.y T (L j) (c j)) (r.prefNeg T) := by
  refine r.support .line (fun i => (T i).sufStripe (κ i) ι) h hb ?_ ?_
  · exact fun j => r.y_add_pref T (h j) (hc j)
  · simp only [StairSide.finish, Tile.full_sufStripe, Reading.point_top]
    exact (r.ends_pref T).add

theorem y_bound [CompleteSpace S.Flag] (h : ∀ j, S.Clean (L j))
    (hc : ∀ j, ∀ᶠ i in U.f, ∀ a, PrimitiveVec ((T i).tail ∘ c j i a))
    (hb : S.Framed κ (fun j i a => (T i).tail ∘ c j i a)) :
    FrameBound (frameSum (fun j => r.y T (L j) (c j))) r.full
      (pairing (r.prefNeg T) (r.prefNeg T)) :=
  (r.ends_pref T).symm.bound (r.y_support T h hc hb)
    (fun j => (r.parallel_y T (h j)).symm)

end

end OAI.NumberTheory.Langlands.Panel.Session.Register
