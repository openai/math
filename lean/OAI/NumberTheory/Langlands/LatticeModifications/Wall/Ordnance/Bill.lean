module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Show

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

/-!
# For reading the finite statements as polynomial bills
-/

namespace Wall.Ordnance
open _root_.CategoryTheory _root_.Filter _root_.Topology Lab Euler Collapse Till
open scoped NNRat CoeffNorm

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {q : Counter S σ}

namespace Offer
variable {w : A.Offer σ} {b : A.ChartBook σ} {t : RateTag} {r K : ℝ}

/-- Interpreting the quantitative cost in polynomial terms. -/
theorem Rate.printed_estimate (rate : w.Rate b t r K)
    {P s k} (m : w.Menu P s k) :
    ∀ᶠ Y : A.Rig in atTop, ∀ ⦃h : b.shelf.Active Y⦄ (a : w.House P s k b h)
      (u : Rated (b.q Y)) ⦃z x l m scale⦄,
      PriceBox (b.q Y) z x l r m scale →
      ∀ c, ‖runeAt x l (plate a c u.read)‖ ≤
        K * (rateCap t l.length u.dim r m scale * u.mass z) * ‖P.step c‖ := by
  filter_upwards [rate m] with Y h _ a u _ _ _ _ _ p c
  erw [← Paper.plate]
  exact h a _ _ (u.cap p t) c

end Offer

variable [Module ℚ≥0 q.dir.desk.E] {D : ℕ}
variable [TillLaw] [RateTheorem]

/-- The polynomial answer at an equipped till is literally characterized
on each scripted carrier by differentiation according to that entry,
adding over triangles. -/
theorem read_iff {t : Till q.dir} (h : t.Equipped D) {s} (hs : q.dir.Eligible s)
    (Q : t.home.C.Obj → q.desk.Poly) :
    Q = (fun X => (rated_single h X).read s) ↔
      q.desk.Reads t.home.C.triCat t.sp t.home.P.χ s Q := by
  let v := (TillLaw.valid h).register
  exact ⟨fun e => e ▸ v.reads hs.sound,
    fun i => funext fun X => v.laws.unique hs.sound i (v.reads hs.sound) X (v.top X)⟩

variable [BookLaw] [Price.InitialAPI] {I : Type} {U : UFrame I} {T : I → Till q.dir}

/-- Limit billing semantics at `rated_limit`. -/
theorem merger_bill (v : Fleet U T D) :
    let w := rated_limit v
    (∀ X : (merger U T).C.Obj, ∃ a : (hall U T).bup.pre.Obj, Nonempty ((hall U T).bup.ob a ≅ X)) ∧
    (∀ ⦃s⦄, q.dir.Eligible s →
      IsCharge (C := (merger U T).C.triCat) (fun X => (w X).read s)) ∧
    (∀ ⦃X⦄, (arrow U T q.desk.top).Ward X → (w X).vertical_free) ∧
    (∀ (a : (hall U T).bup.pre.Obj) (X : (merger U T).C.Obj) (_e : (hall U T).bup.ob a ≅ X),
      Tendsto (fun i => (T i).home.P.χ (a.1 i)) U.f (𝓝 (w X).χ) ∧
      (∀ ⦃z⦄, z ∈ q.dir.cone.ctube →
        Tendsto (fun i => (T i).home.P.fare z (a.1 i)) U.f (𝓝 ((merger U T).P.fare z X))) ∧
      ∀ ⦃s⦄, q.dir.Eligible s →
        Tendsto (fun i => (T i).register.read s (a.1 i)) U.f (𝓝 ((w X).read s))) :=
  ⟨v.league.crew.stock.inPrint.valid.exists_rep, fun _ => v.salary_charge,
    fun _ => scroll_vertical_free v, fun a _ e =>
      ⟨v.league.euler_limit a e,fun _ h => v.league.fare_limit h a e,
        fun _ h => v.salary_limit h a e⟩⟩

end Wall.Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications
