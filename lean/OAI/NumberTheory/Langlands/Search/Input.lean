module

public import OAI.NumberTheory.Langlands.Route
public import OAI.NumberTheory.Langlands.Search.ResponseDef
public import OAI.NumberTheory.Langlands.Search.Lower

/-!
# Upper search input

A root tray across the search ultrafilter, admitting routes. `Credit` certificates
combine response bounds of routes over packets of tests. Downstream of the upper
estimate theorem, one can use the certificates to recognize tests with tight bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open Filter

variable {I : Type} (d : Setup I)
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  (H : ∀ w : d.Ω, Score (L w.2) → Score (S w))
  (h : ∀ w, S w → EReal)
  (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2))

/-- Root cut, common to all tests. -/
def searchCut (w : d.Ω) : S w := (x w).region (H w) 0

/-- A test admitting routes for arbitrarily small tolerance, at fixed meters. -/
def Witness (f : ∀ i, Score (L i)) (V : Ax d.g → ℝ) : Prop :=
  (∀ j, 0 < V j) ∧
    ∀ r : ℝ, 0 < r →
      ∀ᶠ w in d.W.f, Route (H w) (h w) (d.cfg w) r V 0 (x w) (f w.2)

structure UpperInput : Prop where
  lower : Lower d H (fun w => (x w).exact (H w))
  lift : ∀ᶠ w in d.W.f, IsGLift (d.cfg w).Λ (H w)
  budget : ∀ᶠ w in d.W.f, IsBudget (h w)
  cheap : ∀ᶠ w in d.W.f, ∀ l s,
    Cheap (H w) (h w) ((x w).proxy l s) (tailBase d.g (d.n w.2) ^ 2)
  path : ∃ f V, Witness d H h x f V

/-- Sum certificate at a strike `a`. -/
inductive Credit (a : ℝ) : (∀ i, Score (L i)) → ℝ → Prop
  | single {f V} : Witness d H h x f V → Credit a f (response V a)
  | add {f g r s} : Credit a f r → Credit a g s → Credit a (f + g) (r + s)
  | ae {f g r} : Credit a f r → (∀ᶠ i in d.U.f, f i = g i) → Credit a g r

end OAI.NumberTheory.Langlands.Search
