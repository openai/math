module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tartan.Mesh
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
import OAI.NumberTheory.Langlands.LatticeModifications.Tartan.Tail
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.Mesh

/-! Geometric meshes settle deficits whenever there's a bound by volume. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tartan

open Filter Topology Set MeasureTheory

open Pair

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}

/-- Cell price controlled by sticker × volume. The sticker may depend on the
pair of indices. No normalization across the hall. -/
def Metered {x y : Hall S} (d : Deal x y (Jordan μ)) : Prop :=
  ∀ i j, ∃ c : ℝ, ∀ a, |d.mass i j a| ≤ μ.real a * c

private theorem add_fees {I : Type} [Finite I] (f : I → Jordan μ → ℝ)
    (h : ∀ i, ∃ c : ℝ, ∀ a, |f i a| ≤ μ.real a * c) :
    ∃ c : ℝ, ∀ a, |∑ᶠ i, f i a| ≤ μ.real a * c := by
  choose c hc using h
  let := Fintype.ofFinite I
  refine ⟨∑ i, c i, fun a => ?_⟩
  rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hc i a)

variable {x : Hall S} {y : Hall S} {d : Deal x y (Jordan μ)}

theorem Metered.batch (h : Metered d) : Metered d.batch := by
  have hr : Metered d.batchR := by
    rintro i (_ | f)
    · exact h i _
    · exact add_fees (fun j => d.mass i (f j)) (fun _ => h _ _)
  rintro (_ | f) j
  · exact hr _ j
  · exact add_fees (fun i => d.batchR.mass (f i) j) (fun _ => hr _ _)

variable {bank : Bank S}

section
variable [IsFiniteMeasureOnCompacts μ] [T1Space Z]
  {Ω : Jordan μ} {π : ℕ → Finpartition Ω}

/-- Cokernel/exhaustion deficit tends to zero along each geometric mesh. -/
theorem exhaust (h : Metered d) (ok : d.Good bank) (m : Mesh π)
    (i j) : Tendsto (fun n => d.deficit i j (π n)) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := h i j
  refine transfer m (fun a => len S (d.ker i j a).quot) c (d.mass i j Ω)
    (fun a => ?_) ?_ (ok.deficit_nonneg i j) (ok.tendsto_deficit i j)
  · exact Length.nonneg ..
  · intro a ha
    have le := sub_nonneg.mp (ok.deficit_nonneg i j (.indiscrete ha))
    rw [show (Finpartition.indiscrete ha).parts = {a} from rfl, Finset.sum_singleton] at le
    exact le.trans ((le_abs_self _).trans (hc a))

theorem fine (h : Metered d) (ok : d.Good bank) (m : Mesh π)
    {g : Booth x} {b : Booth y} (hg : g.Good) (hb : b.Good) :
    d.Fine g b π := by
  have := hg.projects.ok.finite
  have := hb.projects.ok.finite
  let := Fintype.ofFinite g.Label
  let := Fintype.ofFinite b.Label
  refine ⟨m.nested, ?_⟩
  simpa [Deal.error, finsum_eq_sum_of_fintype] using
    tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => exhaust h ok m (g.idx i) (b.idx j)

end

private theorem same_bill (h : Metered d) (ok : d.Accounts bank)
    {a a' : Jordan μ} (e : (a : Set Z) =ᵐ[μ] (a' : Set Z))
    (i : Deal.Input bank x) (j : Deal.Input bank y) :
    d.bill bank a i.value j.value = d.bill bank a' i.value j.value := by
  rw [ok.account _ i j, ok.account _ i j]
  have law := ok.law _ _ i.good j.good
  have add := law.additive i.quoted j.quoted
  rw [add.split a a', add.split a' a]
  have null (s : Jordan μ) (hs : μ s = 0) : d.pair i.g j.g i.value j.value s = 0 := by
    obtain ⟨_, rate⟩ := h i.g.box j.g.box
    have r : μ.real s = 0 := by simp [Measure.real, hs]
    have zero : d.mass i.g.box j.g.box s = 0 := by simpa [r] using rate s
    obtain ⟨_, hi⟩ := i.quoted
    obtain ⟨_, hj⟩ := j.quoted
    simpa [zero] using law.bound s hi hj
  rw [null _ (ae_eq_set.mp e).1, null (a' \ a) (ae_eq_set.mp e).2, inf_comm]

universe u

theorem same_color {l r : Hall.{u} S} {D : Deal l r (Jordan μ)}
    (h : Metered D) (ok : D.batch.Accounts bank)
    {a a' : Jordan μ} (e : (a : Set Z) =ᵐ[μ] (a' : Set Z))
    {χ : l.cat → ℂ} {ψ : r.cat → ℂ}
    (i : Deal.Lit bank l χ) (j : Deal.Lit bank r ψ) :
    D.color bank a χ ψ = D.color bank a' χ ψ := by
  obtain ⟨g, hg, K, hx⟩ := i
  obtain ⟨b, hb, L, hy⟩ := j
  have aux {s t} (hs : Quotes bank g.station s K) (ht : Quotes bank b.station t L) :
      D.batch.bill bank a s t = D.batch.bill bank a' s t :=
    same_bill h.batch ok e ⟨_, _, hg, _, hs⟩ ⟨_, _, hb, _, ht⟩
  unfold Deal.color Deal.ink
  apply Complex.ext
  · rw [complex_re, complex_re, aux hx.1 hy.1, aux hx.2 hy.2]
  · rw [complex_im, complex_im, aux hx.1 hy.2, aux hx.2 hy.1]

/-- All slot pairs exhaust on *each* mesh, and all good booth pairs
see it as fine for reading in the Hub. -/
structure Settles (d : Deal x y (Jordan μ)) : Prop where
  exhaust {Ω} {π : ℕ → Finpartition Ω} (m : Mesh π) (i j) :
    Tendsto (fun n => d.deficit i j (π n)) atTop (𝓝 0)
  fine {Ω} {π : ℕ → Finpartition Ω} (m : Mesh π) {g : Booth x} {b : Booth y}
    (hg : g.Good) (hb : b.Good) : d.Fine g b π

theorem settles [IsFiniteMeasureOnCompacts μ] [T1Space Z]
    (h : Metered d) (ok : d.Good bank) : Settles d where
  exhaust := exhaust h ok
  fine m := fine h ok m

end OAI.NumberTheory.Langlands.LatticeModifications.Tartan
