module

public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.Single
public import OAI.NumberTheory.Langlands.Price.InitialAPI
public import OAI.NumberTheory.Langlands.Price.RiseDef
import OAI.NumberTheory.Langlands.Probe.TraceAt
import OAI.NumberTheory.Langlands.Probe.Tuned
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Vertical estimates for univariate probe models (seam)
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG Filter Topology

variable {C D : TriCat.{0}} {d : ℕ}

/-- Vertical price laws for d roots. -/
structure Vertical (d : ℕ) (U : ℂ → Price C) : Prop where
  poly : Price.IsPolyOn U Price.uhp d
  initial : Price.Initial U d
  rise (x : ℝ) : Price.Rise (fun y => U ⟨x,y⟩) (d * 2)

lemma Vertical.laws [Price.InitialAPI] {U : ℂ → Price C}
    (h : Vertical d U) : Price.InitialLaws U d :=
  Price.InitialAPI.laws h.poly h.initial (Nat.cast_nonneg _)

lemma Vertical.display {U : ℂ → Price C} {V : ℂ → Price D} {F : C ⥤ D}
    (h : Vertical d V)
    (g : ∀ z ∈ Price.uhp, (U z).Display (V z) F) : Vertical d U where
  poly := by
    obtain ⟨f,v⟩ := h.poly
    refine ⟨f ∘ F.obj, ?_, ?_, fun X => v.deg _⟩
    · exact Tuned.continuousOn F.obj (fun z hz => Tuned.display (g z hz)) v.continuousOn
    · exact fun _ hz X => (v.eval hz _).trans ((g _ hz).charge X)
  initial := by
    intro z hz X
    have e : (fun w => (V w).Z (F.obj X)) =ᶠ[𝓝 z] fun w => (U w).Z X :=
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono
        fun _ hw => (g _ hw).charge X
    rw [← (g _ hz).charge X, ← (g _ hz).mass X, ← e.deriv_eq]
    exact h.initial hz _
  rise x := by
    have f (y) (hy : 0 < y) := g ⟨x,y⟩ hy
    constructor
    · exact (h.rise x).K_nonneg
    · intro s t hs le X
      rw [← (f s hs).mass, ← (f t (hs.trans_le le)).mass]
      exact (h.rise x).mono hs le _
    · intro s t hs le X
      have ht := hs.trans_le le
      rw [← (f s hs).mass, ← (f t ht).mass, ← (f s hs).charge, ← (f t ht).charge]
      exact (h.rise x).charge hs le _
    · intro s t hs le p X
      have ht := hs.trans_le le
      rw [← (f s hs).mass, ← (f t ht).mass, ← (f s hs).r, ← (f t ht).r]
      exact (h.rise x).test hs le _ _
    · intro s t u hs le k X
      have ht := hs.trans_le le
      rw [← (f s hs).mass, ← (f t ht).mass, ← (f u (ht.trans_le k)).mass]
      exact (h.rise x).speed hs le k _

lemma View.pt_poly {Γ : (Unit → ℚ) → C ⥤ D} {P V}
    (h : View (one d) Γ P V) :
    Price.IsPolyOn (fun z => V (pt z)) Price.uhp d := by
  have eq (z : ℂ) : pt z = 0 + z • pt (1 : ℂ) := by
    funext i
    simp [pt]
  conv => arg 1; ext z; rw [eq]
  simpa only [dim, one, Fintype.sum_unique] using h.linearPath 0 (pt 1)
    (s := Price.uhp) (by intro z hz; dsimp only; rw [← eq]; exact fun _ => hz)

class VerticalAPI : Prop where
  vertical {d : ℕ} {A : DGCat.{0}} [Stable A] {P : Price A.triCat} {V} :
    Model (one d) (tests ℚ (one d) A) P V → P.Complete → Vertical d (fun z => V (pt z))

lemma vertical [VerticalAPI] [PricingAPI] (d : ℕ)
    {A : DGCat.{0}} [Stable A] (P : {p : Price A.triCat // p.Complete}) :
    Vertical d (fun z => price (one d) P (pt z)) :=
  VerticalAPI.vertical (model _ P) P.property

end OAI.NumberTheory.Langlands.Probe
