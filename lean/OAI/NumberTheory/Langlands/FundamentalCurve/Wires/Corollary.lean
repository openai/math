module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BinaryResults
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compact

/-!
# Consequences of selection

Reading the division quotient, and `fc:binary:compact` cancellation.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
    {D : W.Denoms} {U : Pattern G.Z} {X Y X' Y' : W.C} {f : G.Z → G.Z → Mor X Y}

/-- Off the denominator plateau, a quotient is composition with the
inverse. (`Quotient.zero` describes the other case.) -/
theorem Quotient.value {d : G.Z → G.Z → Mor X' Y} {q} (h : Quotient U d f q)
    {x y} (e : IsoA X' Y) (he : e.hom = d x y) :
    q x y = f x y ≫ₐ e.inv := by
  rw [← h.seq, ← he, Mor.seq_assoc, e.hom_inv, Mor.seq_aid]

theorem Quotient.tensor_value {d : G.Z → G.Z → Mor X' Y'} {q}
    (h : Quotient U (fun x y => Y ◁ₐ d x y) (fun x y => f x y ▷ₐ Y') q)
    {x y} (e : IsoA X' Y') (he : e.hom = d x y) :
    q x y = f x y ⊗ₐ e.inv := by
  rw [h.value ((IsoA.refl Y).tensor e) (by rw [← he]; rfl)]
  exact wr_seq_wl ..

namespace Denoms

variable [A.Rich] [W.Compactifies] [W.Laws] (s : D.Selection)
include s


theorem Selection.zero_of_compact (hf : D.Selected f)
    {C} (hc : IsCompact C) (k : ∀ x y, x / y ∉ C → f x y = 0) :
    f = 0 :=
  funext (fun x => funext ((s.eligible hf).zero_of_compact hc k x))

variable [D.Laws]

theorem Selection.pre (hf : D.Selected f)
    {d : G.Z → G.Z → Mor X' X} (hd : D.Has U d)
    (hf₀ : ∀ x y, d x y ≫ₐ f x y = 0) :
    f = 0 := by
  apply s.zero_of_compact hf U.isCompact
  intro x y hn
  obtain ⟨e, he, _⟩ := Laws.pole hd x y (U.of_notMem hn)
  rw [← Mor.aid_seq (f x y), ← e.inv_hom, he, Mor.seq_assoc, hf₀, Mor.seq_zero]

theorem Selection.post (hf : D.Selected f)
    {d : G.Z → G.Z → Mor Y Y'} (hd : D.Has U d)
    (hf₀ : ∀ x y, f x y ≫ₐ d x y = 0) :
    f = 0 := by
  apply s.zero_of_compact hf U.isCompact
  intro x y hn
  obtain ⟨e, he, _⟩ := Laws.pole hd x y (U.of_notMem hn)
  rw [← Mor.seq_aid (f x y), ← e.hom_inv, he, ← Mor.seq_assoc, hf₀, Mor.zero_seq]

end Denoms

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
