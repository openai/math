module

public import OAI.CategoryTheory.Langlands.GenRedGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox
public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-! Width-window awards. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands
open Ordinary Filter Topology
open scoped Ac

variable [GenericKit.{0}]
variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] {X : I → Type}
variable (c : Capsule C X) (U : UFrame I) (t : ℕ → ∀ i, X i → Prop) (r : ℝ) (d : I → ℝ)

abbrev Offers (i : I) := Sb (win (d i) (c.bundle i))

abbrev pages (i : I) (n : ℕ) : Set (c.Offers d i) :=
  genRed (d i) '' c.inbox t i n

abbrev reads (y : ∀ i, c.Cuts i) (i : I) : c.Offers d i := genRed (d i) (y i)

abbrev WinAward :=
  Ordinary.Valid U (fun i => d i * c.mass i) (fun i => d i * c.unit i) r (c.pages t d)

abbrev WinLower :=
  Ordinary.Lower U (fun i => d i * c.mass i) (fun i => d i * c.unit i) r (c.pages t d)

variable {c U t r d}

lemma winAward_iff {y : ∀ i, c.Offers d i} :
    c.WinAward U t r d y ↔
      Fits U (fun i => d i * c.unit i) r y ∧
      ∀ n, ∀ ε > 0, ∀ᶠ i in U.f, ∀ x, t n i x →
        gap (genRed (d i) (c.cut i x)) (y i) ≤ ε * (d i * c.mass i) := by
  constructor
  · intro h
    exact ⟨h.fits, fun n ε hε => (h.hits n ε hε).mono fun i hi x hx =>
      hi _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩⟩
  · rintro ⟨a,b⟩
    refine ⟨a, fun n ε hε => (b n ε hε).mono ?_⟩
    rintro i hi _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact hi x hx

lemma Award.win {y} (h : c.Award U t r y) (hd : ∀ᶠ i in U.f, 0 ≤ d i) :
    c.WinAward U t r d (c.reads d y) where
  fits ε hε := by
    filter_upwards [hd, h.fits ε hε] with i hi hi'
    rw [reads, rk_genRed, max_eq_left hi, mul_left_comm (r+ε)]
    exact mul_le_mul_of_nonneg_left hi' hi
  hits n ε hε := by
    filter_upwards [hd, h.hits n ε hε] with i hi hi'
    rintro _ ⟨z,hz,rfl⟩
    refine ((genRedMono (d i) _).gap_le z (y i)).trans ?_
    rw [genRedMono_scale, max_eq_left hi, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (hi' z hz) hi

lemma award_of_win {y} (h : ∀ d : I → ℝ, (∀ i, 1 ≤ d i) → c.WinAward U t r d (c.reads d y)) :
    c.Award U t r y where
  fits ε hε := by
    simpa [reads, rk_genRed] using (h (fun _ => 1) (fun _ => le_rfl)).fits ε hε
  hits n ε hε := by
    let D := {d : ℝ // 1 ≤ d}
    have : Nonempty D := ⟨1,le_rfl⟩
    have all : ∀ᶠ i in U.f, ∀ d : D, ∀ x, t n i x →
        gap (genRed d.1 (c.cut i x)) (genRed d.1 (y i)) ≤ ε * (d.1 * c.mass i) := by
      exact U.eventually_forall.mpr fun d =>
        (winAward_iff.mp (h (fun i => (d i).1) (fun i => (d i).prop))).2 n ε hε
    filter_upwards [all] with i hi
    rintro _ ⟨x,hx,rfl⟩
    refine le_of_tendsto (tendsto_gap_genRed _ _) ((eventually_ge_atTop (1:ℝ)).mono fun d hd => ?_)
    rw [div_le_iff₀ (by linarith : 0 < d), mul_assoc, mul_comm _ d]
    exact hi ⟨_,hd⟩ x hx

lemma WinLower.rdist (hl : c.WinLower U t r d)
    {x y} (hx : c.WinAward U t r d x) (hy : c.WinAward U t r d y)
    (hd : ∀ᶠ i in U.f, 0 < d i) :
    Tendsto (fun i => rdist (x i) (y i) / (d i * c.unit i)) U.f (𝓝 0) :=
  hx.tendsto_rdist hy hl (hd.mono fun i hi => mul_pos hi (c.unit_pos i))

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
