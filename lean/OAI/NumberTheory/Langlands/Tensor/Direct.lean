module

public import OAI.NumberTheory.Langlands.Tensor.Simulates

/-! 
# Placed tensor dictionary: direct sums

Lean often exploits sparse arrays and in particular represents
direct sum along `s` by displaying the diagonal where each site
uses the same summand. We check explicitly that rectangular
direct sum (disjoint basis blocks, entries zero off that diagonal)
is the same `Test`. As usual, experiments on actually sparse
summands come to the same thing by padding each summand to a
rectangular shape.
 -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open scoped Classical BigOperators

namespace Format

variable {X ι : Type}

/-- Encoding of direct sum, given placing one rectangular display
per summand. Thus entries in direct sum can equivalently be placed
in the diagonal of blocks in a rectangular array
(`Encodes.mk`, zero elsewhere). For an already rectangular input
use `Encodes.id` at each summand. For a sparse input, we can use
`On.encodes_code` as usual.

Rectangular legs are indexed here by a list of sites whose range is
exactly the site set. -/
theorem direct_blocks
    {α : ι → Type} {κ : Type} [Finite κ] {β : ι → κ → Type}
    {s : Finset X} {p : κ → X} (hp : Set.range p = s)
    (hs : s.Nonempty)
    (A : ∀ i, Format X (α i)) (hA : ∀ i, (A i).On s)
    (f : ∀ i, α i → ∀ j, β i j)
    (hf : ∀ i, (A i).Encodes (.legs p) (f i)) :
    (direct s hs A hA).Encodes (.legs p)
      (fun z j => (⟨z.1,f z.1 z.2 j⟩ : Σ i, β i j)) := by
  rintro x ⟨i,a⟩ ⟨k,b⟩
  rw [legs_eqAt]
  by_cases e : i = k
  · subst k
    simpa [legs_eqAt] using hf i x a b
  constructor
  · intro h hx
    obtain ⟨j,hj⟩ := (Set.ext_iff.mp hp x).mpr hx
    exact (e (congr_arg Sigma.fst (h j hj))).elim
  · intro h j hj
    exact (e (direct_eqAt_tag s hs A hA x _ _ ((Set.ext_iff.mp hp x).mp ⟨j,hj⟩) h)).elim

end Format

/-- Equivalently write direct sum in uniform format using a shared
copy of the summand index (e.g. `SpectralInput.direct`). -/
theorem Test.mk_direct_repeated
    {X α K ι : Type} [Zero K] [Finite ι] [Finite α]
    (s : Finset X) (hs : s.Nonempty)
    (A : Format X α) (hA : A.On s) (t : ι → α → K) :
    mk (.direct s hs (fun _ => A) (fun _ => hA)) (fun z => t z.1 z.2) =
      mk ((Format.diag s hs).prod A) (fun z => t z.1 z.2) := by
  refine mk_equiv (Equiv.sigmaEquivProd _ _) ?_ (fun _ => rfl)
  rintro x ⟨i,a⟩ ⟨j,b⟩
  change ((x ∈ s → i = j) ∧ A.eqAt x a b) ↔ _
  by_cases hx : x ∈ s
  · constructor
    · rintro ⟨h,k⟩; cases h hx; simpa using k
    · intro h; cases Format.direct_eqAt_tag _ _ _ _ x _ _ hx h
      simpa using h
  · exact iff_of_true ⟨fun h => (hx h).elim, hA hx _ _⟩ (fun h => (hx h).elim)

end OAI.NumberTheory.Langlands.Tensor
