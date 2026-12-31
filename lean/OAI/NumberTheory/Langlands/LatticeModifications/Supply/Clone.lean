module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Cloning insertion estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Finset Filter
open scoped Ac

section

variable {N : Ac.{0}} [Tensor N] {c : Cost N} {tol : Option ℝ} {e : ℝ}

theorem Insert.Single.congr {X Y X' Y' Z Z' : N} {f : Mor (X ⊗ₒ Y) Z}
    {g : Mor (X' ⊗ₒ Y') Z'} (h : Single c f tol e)
    (hx : X' = X) (hy : Y' = Y) (hz : Z' = Z) (eq : ArrowEq g f) : Single c g tol e := by
  cases hx
  cases hy
  cases hz
  cases eq
  exact h

theorem Insert.Row.congr {ι : Type} [Fintype ι]
    {X Y X' Y' : ι → N} {Z Z' : N} {f : ∀ i, Mor (X i ⊗ₒ Y i) Z}
    {g : ∀ i, Mor (X' i ⊗ₒ Y' i) Z'} {k} (h : Row c f k tol e)
    (hx : X' = X) (hy : Y' = Y) (hz : Z' = Z) (eq : ∀ i, ArrowEq (g i) (f i)) :
    Row c g k tol e := by
  cases hx
  cases hy
  cases hz
  rw [show g = f from funext fun i => (eq i).eq]
  exact h

end

def Scale.Match (F : Face) (K : Kit) (s t : Scale) :=
  ∀ m : Marker, m.slots = F.slots → m.word.Fits F → m.word ⊆ K.tokens →
    s.unit m = t.unit m

variable {F : Face} {R ε δ η : ℝ} {r : ℕ} {vol : (Col → ℝ) → ℝ}

section

variable {K : Kit} {s t : Scale}

namespace Scale.Match
variable (h : Match F K s t)
include h

lemma atTest {A m} (p : TestWord F K R A m) : s.unit m = t.unit m :=
  h m p.slots (p.fits.mono p.marked.subset) (p.marked.subset.trans p.valid)

lemma atBank {A m} (p : TestWord F K R A m)
    {j : Bank} (a : j.Fits K A m) (i) : s.unit (j.mark i) = t.unit (j.mark i) :=
  have k := (j.subset i).trans a.2.1
  h _ (a.1.trans p.slots) (p.fits.mono k) (k.trans p.valid)

end Scale.Match

variable {N : Ac.{0}} [Tensor N] {c : Cost N} {b b' : Book N Token}

/-- Clone when pages agree on the inventory. -/
theorem Checks.clone (p : Checks K F s b c vol R ε δ η r)
    (h : Scale.Match F K s t) (a : Book.Agrees K.tokens b' b) :
    Checks K F t b' c vol R ε δ η r where
  rank x := by rw [←h.atTest x,a.obj x.valid]; exact p.rank x
  insert x y d e := by
    rw [←h.atTest x]
    have u := union_subset x.valid y.valid
    intro _ _
    exact Insert.Single.congr (p.insert x y d e) (a.obj x.valid) (a.obj y.valid) (a.obj u)
      (a.mul ⟨d,rfl⟩ u)
  trim x y d e g := by
    rw [←h.atTest x,←h.atTest y]
    have u := union_subset x.valid y.valid
    intro _ _
    exact Insert.Single.congr (p.trim x y d e g) (a.obj x.valid) (a.obj y.valid) (a.obj u)
      (a.mul ⟨d,rfl⟩ u)
  bank := by
    intro A C m x y plain d ne j f k l tol g
    have e : j.copies s m = j.copies t m := by
      funext i
      rw [Bank.copies,Bank.copies,h.atTest y,h.atBank y f]
    have w i := (j.subset i).trans f.2.1
    rw [←e]
    rw [←h.atTest y] at g ⊢
    have u := union_subset x.valid y.valid
    intro _ _
    refine Insert.Row.congr
      (f:=fun i => b.mul (A ∪ j.word i) (C \ j.word i) (A ∪ C))
      (g:=fun i => b'.mul (A ∪ j.word i) (C \ j.word i) (A ∪ C))
      (p.bank x y plain d ne j f k l tol g) ?_ ?_ (a.obj u) ?_
    · exact funext fun i => a.obj (union_subset x.valid ((w i).trans y.valid))
    · exact funext fun _ => a.obj (sdiff_subset.trans y.valid)
    · exact fun i => a.mul ⟨disjoint_union_left.mpr
        ⟨d.mono_right sdiff_subset,disjoint_sdiff⟩, by
          rw [Finset.union_assoc,union_sdiff_of_subset (w i)]⟩ u
  ratio := by
    intro C m y ne j f
    simpa only [Bank.ratio,h.atTest y,h.atBank y f] using p.ratio y ne j f

end

theorem Positive.clone {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {K K' : I → Kit} {s t : I → Scale} {b b' : ∀ i, Book (N i) Token}
    {c : ∀ i, Cost (N i)} (p : Positive U K F s b c vol)
    (e : ∀ᶠ i in U.f, K i = K' i ∧ Scale.Match F (K' i) (s i) (t i) ∧
      Book.Agrees (K' i).tokens (b' i) (b i)) :
    Positive U K' F t b' c vol := by
  refine ⟨p.continuous,?_⟩
  intro R ε δ w g
  obtain ⟨_,h,j,k⟩ := p.checks R ε δ w g
  refine ⟨_,h,j,?_⟩
  filter_upwards [e,k] with _ ⟨r,u,v⟩ k
  rw [r] at k
  exact k.clone u v

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
