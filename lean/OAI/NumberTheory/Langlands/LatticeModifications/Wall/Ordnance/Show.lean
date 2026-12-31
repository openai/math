module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleWard

/-!
# Excerpts in polynomial notation
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Lab Ordnance _root_.Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

namespace Ordnance
open Collapse Till
open scoped NNRat

variable {q : Counter S σ}

/-- A reading of scripts on some object with full cost semantics. -/
structure Rated (q : Counter S σ) extends Paper q where
  mass : (q.desk.ι → ℂ) → ℝ
  dim : ℕ
  cap {z x l r m a} (p : PriceBox q z x l r m a) (tag) :
    (toPaper.meter (runeAt x l)).Cap tag r
      (rateCap tag l.length dim r m a * mass z)

section
variable [Module ℚ≥0 q.dir.desk.E] [TillLaw] [RateTheorem]
    {dim : ℕ}

def rated_single {t : Till q.dir} (h : t.Equipped dim) (X : t.home.C.Obj) : Rated q :=
  ⟨parchment h X,fun z => (t.home.P.fare z X).m,dim,cap_parchment h X⟩

variable [BookLaw] [Price.InitialAPI]
    {I : Type} {U : UFrame I} {T : I → Till q.dir}

def rated_limit (v : Fleet U T dim) (X : (merger U T).C.Obj) : Rated q :=
  ⟨scroll v X,fun z => ((merger U T).P.fare z X).m,dim,cap_scroll v X⟩

end



def Paper.vertical_free (u : Paper q) :=
  ∀ e, Euler.diff (q.desk.deriv (q.desk.v e)) u.χ = 0

lemma scroll_vertical_free
    [Module ℚ≥0 q.dir.desk.E] [TillLaw] [RateTheorem] [BookLaw] [Price.InitialAPI]
    {dim : ℕ} {I : Type} {U : UFrame I} {T : I → Till q.dir}
    (v : Fleet U T dim)
    {X} (w : (arrow U T q.desk.top).Ward X) :
    (scroll v X).vertical_free :=
  v.league.ward_zero (v.league.lift _) w

lemma Interval.plate_defect {b : B.ChartBook ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : Chord B τ B ρ}
    {m : Interval} {u : (A.usingLabels B.D).Offer σ} {v : B.Offer τ}
    {Y} {h : b.shelf.Active Y} {P s k n}
    {a : u.Serve P s k f b h} {a' : v.Serve P s n g b h}
    (e : ∀ i, m.hears _ (a i).load (a' i).load)
    (c) :
    ∃ D ∈ (b.q Y).desk.vertical, ∀ p : Paper (b.q Y),
      Offer.plate a c p.read - m.ratio • Offer.plate a' c p.read = Euler.diff D p.χ ∧
      ((m ≠ wall ∨ p.vertical_free) →
        Offer.plate a c p.read = m.ratio • Offer.plate a' c p.read) := by
  let F := fun u : Meter (b.q Y) =>
    Offer.plate a c u.eval - m.ratio • Offer.plate a' c u.eval
  have i : F ∈ m.loss (b.q Y) :=
    Interval.batch_loss (P.factors s c) _ _
      (fun _ => (a _).eligible) (fun _ => (a' _).eligible) e
  obtain ⟨D,w,z⟩ := Interval.loss_vertical i
  refine ⟨D,w,fun p => ?_⟩

  have j (L : (b.q Y).desk.Poly →ₗ[ℂ] ℂ) :
      L (Offer.plate a c p.read - m.ratio • Offer.plate a' c p.read) = F (p.meter L) := by
    rw [map_sub,map_smul,← p.plate,← p.plate]
  constructor
  · apply MvPolynomial.ext; intro x
    exact (j (MvPolynomial.lcoeff ℂ x)).trans (z _ _ (p.plays _))
  · intro e
    apply sub_eq_zero.mp
    apply MvPolynomial.ext; intro x
    rw [AddMonoidAlgebra.coeff_zero]
    refine (j (MvPolynomial.lcoeff ℂ x)).trans ?_
    rcases e with n|n
    · rw [Interval.loss_bot n,Submodule.mem_bot] at i
      rw [i]; rfl
    · exact (p.plays _).no_loss i n

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
