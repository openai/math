module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Sectors

/-! # Scored generator tests for the arithmetic comparison step (§K5)

The coefficient matrix of the generator has full row rank.
Scores are on columns, with **log units**: applying embedding σ to the
coefficients and multiplying columns by exponentials of scores gives the
actual generator. Typically the score function factors through the port
at one site, for the rectangular sector method.

This file gives the test data and evaluation, and basic operations to
compile PP presentation row systems into these tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Classical

variable {I X Y : Type}

/-- A row test with arbitrary real log-scores on its columns. -/
structure RowTest (X : Type) where
  g : Gen X
  score : g.portLayout.port → ℝ

namespace RowTest

variable (t : RowTest X)

/-- Volume bridge room certificate. -/
def HasRoom (d : ℝ) : Prop :=
  Room t.g.portLayout.net d (fun j => ∃ i, t.g.mat i j ≠ 0)

/-- Actual generator: coefficient image followed by scoring the columns. -/
@[implicit_reducible]
def eval (σ : Places.Arch) : Gen X where
  portLayout := t.g.portLayout
  mat := Matrix.of (fun i j => σ (t.g.mat i j) * Real.exp (t.score j))
  surj := by
    intro y
    obtain ⟨x,hx⟩ := t.g.surj (σ.symm ∘ y)
    refine ⟨fun j => (Real.exp (t.score j) : ℂ)⁻¹ * σ (x j), ?_⟩
    ext i
    have e (j) : (Real.exp (t.score j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.exp_pos _).ne'
    simpa only [mulVec, dotProduct, of_apply, mul_assoc, mul_inv_cancel_left₀ (e _),
      map_sum, map_mul, Function.comp_apply, AlgEquiv.apply_symm_apply] using
      congrArg σ (congrFun hx i)

theorem eval_mat (σ : Places.Arch) (i : X) (j : t.g.portLayout.port) :
    (t.eval σ).mat i j = σ (t.g.mat i j) * Real.exp (t.score j) :=
  rfl

theorem hasRoom_mono {d e : ℝ} (h : t.HasRoom d) (hle : d ≤ e) : t.HasRoom e :=
  Room.mono h hle (fun _ => id)

theorem hasRoom_port : t.HasRoom (Fintype.card t.g.portLayout.port) :=
  Room.full _ _

@[implicit_reducible]
def rows (r : Y → X) (hr : Function.Injective r) : RowTest Y where
  g := t.g.rows r hr
  score := t.score

theorem eval_rows (r : Y → X) (hr : Function.Injective r) (σ : Places.Arch) :
    (t.rows r hr).eval σ = (t.eval σ).rows r hr := rfl

theorem hasRoom_rows (r : Y → X) (hr : Function.Injective r)
    {d : ℝ} (h : t.HasRoom d) : (t.rows r hr).HasRoom d :=
  Room.mono h le_rfl (fun _ ⟨i,hi⟩ => ⟨r i,hi⟩)

private theorem gen_congr {m : PortLayout} {A B : Matrix X m.port ℂ}
    {ha : Surj A} {hb : Surj B} (h : ∀ i j, A i j = B i j) :
    Gen.mk m A ha = Gen.mk m B hb := by
  cases Matrix.ext h
  rfl

section
variable [Fintype X] (M : Matrix Y X ℂ) (hM : Surj M)

@[implicit_reducible]
def push : RowTest Y where
  g := t.g.push M hM
  score := t.score

theorem eval_push (σ : Places.Arch)
    (hσ : ∀ i j, σ (M i j) = M i j) :
    (t.push M hM).eval σ = (t.eval σ).push M hM := by
  apply gen_congr
  intro i j
  change σ ((M * t.g.mat) i j) * Real.exp (t.score j) = (M * (t.eval σ).mat) i j
  simp only [Matrix.mul_apply, map_sum, map_mul, hσ, eval_mat, Finset.sum_mul, mul_assoc]

theorem hasRoom_push {d : ℝ} (h : t.HasRoom d) :
    (t.push M hM).HasRoom d := by
  apply Room.mono h le_rfl
  rintro j ⟨i,hi⟩
  by_contra! h
  exact hi (show (M * t.g.mat) i j = 0 by simp [mul_apply, h])

end

section

variable [Fintype I] [Nonempty I] {A : I → Type} (ts : ∀ i, RowTest (A i))

/-- Tagged row test; read tags to inherit scores at site zero. -/
@[implicit_reducible]
def sigma : RowTest (Sigma A) where
  g := Gen.sigma (fun i => (ts i).g)
  score q :=
    let i := q.2 ⟨0, PortLayout.zero_mem_tagSites _⟩
    (ts i).score (q.1 i)

theorem sigma_score_tag (i : I) (p : (ts i).g.portLayout.port) :
    (sigma ts).score (PortLayout.tag (fun i => (ts i).g.portLayout) i p) = (ts i).score p := by
  simp [sigma, PortLayout.tag]

theorem at_sigma (h : ∀ i, (ts i).g.portLayout.net.At 0 (ts i).score) :
    (sigma ts).g.portLayout.net.At 0 (sigma ts).score := by
  intro p q hpq
  simp only [sigma]
  rw [hpq.2 ⟨0, PortLayout.zero_mem_tagSites _⟩ rfl]
  exact h _ _ _ (hpq.1 _)

theorem eval_sigma (σ : Places.Arch) :
    (sigma ts).eval σ = Gen.sigma (fun i => (ts i).eval σ) := by
  apply gen_congr
  rintro ⟨i,x⟩ q
  change σ ((Gen.sigma (fun i => (ts i).g)).mat ⟨i,x⟩ q) *
      Real.exp ((sigma ts).score q) =
      (Gen.sigma (fun i => (ts i).eval σ)).mat ⟨i,x⟩ q
  by_cases hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).g.portLayout) i)
  · obtain ⟨p,rfl⟩ := hq
    rw [Gen.sigma_mat_tag, sigma_score_tag]
    exact (Gen.sigma_mat_tag (fun i => (ts i).eval σ) i x p).symm
  rw [Gen.sigma_mat_eq_zero _ _ _ _ hq,
      Gen.sigma_mat_eq_zero (fun i => (ts i).eval σ) _ _ _ hq, map_zero, zero_mul]

private theorem slice (i : I) {d : ℝ} (hd : 0 ≤ d) (h : (ts i).HasRoom d) :
    Room (sigma ts).g.portLayout.net d (fun q => ∃ x, (sigma ts).g.mat ⟨i,x⟩ q ≠ 0) := by
  refine Room.push h hd (f := PortLayout.tag (fun i => (ts i).g.portLayout) i)
    (fun _ _ _ => (PortLayout.tag_rel (fun i => (ts i).g.portLayout) i _ _ _).mpr) ?_
  rintro q ⟨x,hx⟩
  have hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).g.portLayout) i) := by
    by_contra h
    exact hx (Gen.sigma_mat_eq_zero (fun i => (ts i).g) i x q h)
  obtain ⟨p,rfl⟩ := hq
  exact ⟨p, ⟨x, fun he => hx ((Gen.sigma_mat_tag (fun i => (ts i).g) i x p).trans he)⟩, rfl⟩

end

theorem hasRoom_sigma_bool {A : Bool → Type} (ts : ∀ i, RowTest (A i))
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, (ts i).HasRoom d) :
    (sigma ts).HasRoom (d * 2 ^ (sigma ts).g.portLayout.sites.card) := by
  apply Room.mono (Room.merge _ (fun _ ha => (PortLayout.mem_sites ..).mpr (.inr ha)) hd
    (slice ts false hd (h _)) (slice ts true hd (h _))) le_rfl
  rintro q ⟨⟨i,x⟩,hx⟩
  cases i
  · exact Or.inl ⟨x,hx⟩
  exact Or.inr ⟨x,hx⟩

end RowTest

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
