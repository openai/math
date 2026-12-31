module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Masks
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ProgramBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Independent programs give symmetric readings

Core calculation of P4 `pair:reading` (abstracted to grids). The key statements are:

* `Seed.Good.positive_second`: after running a Y program we can realize a mask
  in X.
* `Seed.Valid.read`: then running an X program gives that realization's charge.
* To get the same number in the opposite order use `Program.read_swap` in
  `Program/ProgramLength.lean`.

Also `Seed.Good.composite_coker` to identify that realization as a lifted
pointwise cokernel from a specific composite arrow.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] {s t : GridShape}
variable {L : Layout S s} {M : Layout S t}
variable {b : S}

@[simp] lemma Masks.swap_swap (U : Masks L M b) : U.swap.swap = U := by
  funext i j
  simp only [Masks.swap]
  rw [← Mor.seq_pull, cross_cross, Mor.aid_pull]

namespace Seed

open CategoryTheory.Langlands

variable {C D : TriCat.{0}} {E F : Ac.{0}} [Abel E] [Abel F]
variable {G : Grid s C E} {H : Grid t D F} {x : Seed L G} {y : Seed M H}
variable {R : Type*} [AddCommMonoid R] [PartialOrder R] {σ : Scale S R}
variable {χ : C.ac → R} {ψ : D.ac → R}
variable {p : Program (L.wire L.box)} {q : Program (M.wire M.box)}
variable {P : Cert (L.wire L.box)} {Q : Cert (M.wire M.box)}

lemma Good.extendSecond (hx : x.Good σ) {Y : S} (q : Program Y)
    (hb : σ.bat q.bat) {T : C.ac} {U : L.Mask (Y ⊗ₒ b)} {f : Mor (x.w (Y ⊗ₒ b)) T}
    (hf : x.Presents U f) :
    ∃ f' : Mor (x.w (q.wire ⊗ₒ b)) T, x.Presents (fun i => q.extendSecond (U i)) f' := by
  obtain ⟨_, hf⟩ := hx.amplify hb hf
  exact ⟨_, hx.change (tAssoc _ _ _) hf⟩

lemma Valid.read [TensorExact S] (hp : x.Valid σ χ p P) {Y : S} (q : Program Y)
    (hb : σ.bat q.bat) (U : L.Mask (Y ⊗ₒ b)) (hu : P (U L.box))
    {T : C.ac} {f : Mor (x.w (q.wire ⊗ₒ b)) T}
    (hf : x.Presents (fun i => q.second (U i)) f) :
    χ T = p.read q σ.ℓ (U L.box) :=
  hp.length hf (hp.closed.second q hb hu)

variable [IsCancelAdd R] [TensorExact S]

/-- Action of programs on other chains besides the tests. -/
lemma Valid.exact_second (hq : y.Valid σ ψ q Q) (hy : y.Good σ)
    {X : ℕ → S} (d : ∀ n, Mor (X n) (X (n + 1)))
    (U : ∀ n j, Sb (X n ⊗ₒ M.wire j ⊗ₒ b))
    (pos : ∀ n, y.Positive (fun j => (cross _ _ _).hom.pull (U n j)))
    (cert : ∀ n, Q ((cross _ _ _).hom.pull (U n M.box)))
    (hex : ∀ j, σ.ℓ.NExactMod (fun n => d n ▷ₐ (M.wire j ⊗ₒ b)) (fun n => U n j)) :
    σ.ℓ.NExactMod (fun n => d n ▷ₐ (q.wire ⊗ₒ b)) (fun n => q.second (U n M.box)) := by
  have turn {Y : S} {V : ∀ n, Sb (X n ⊗ₒ Y ⊗ₒ b)} :
      σ.ℓ.NExactMod (fun n => Y ◁ₐ (d n ▷ₐ b)) (fun n => (cross _ _ _).hom.pull (V n)) ↔
        σ.ℓ.NExactMod (fun n => d n ▷ₐ (Y ⊗ₒ b)) V :=
    hy.detector.epi_iff _ (fun _ ↦ (cross _ _ _).hom_epic) (fun _ ↦ rfl)
      (fun _ ↦ cross_middle ..)
  rw [← turn]
  simp only [Program.second_cross]
  exact hq.exact _ _ pos cert (fun j ↦ turn.mpr (hex j))

lemma Good.composite_of_tests (hx : x.Good σ)
    {Y : S} (q : Program Y) (U : L.Mask (Y ⊗ₒ b)) {T : C.ac}
    {f : Mor (x.w (q.wire ⊗ₒ b)) T}
    (hf : x.Presents (fun i => q.extendSecond (U i)) f)
    (test : ∀ r : s.Test,
      σ.ℓ.NExactMod (fun n => L.edge r n ▷ₐ (q.wire ⊗ₒ b))
        (fun n => q.second (U (s.atTerm r n)))) :
    ∃ Z, ∃ g : Mor T Z, G.Coker (x.composite q f) g ∧
      x.Presents (fun i => q.second (U i)) (f ≫ₐ g) := by
  refine hx.adjoin (q.cut.incl ▷ₐ b) hf _ (fun i ↦ ?_) test
  rw [Program.second, ← left_range, ← right_range, Sb.range_incl]

variable (hx : x.Good σ) (hy : y.Good σ) (hq : y.Valid σ ψ q Q) (U : Masks L M b)
variable (posX : ∀ j, x.Positive (fun i => U i j))
  (posY : ∀ i, y.Positive (fun j => U.swap j i)) (cert : ∀ i, Q (U.swap M.box i))
include hx hy hq posX posY cert

/-- Recognition for the composite in `pair:reading`. -/
theorem Good.composite_coker {T : C.ac}
    {f : Mor (x.w (q.wire ⊗ₒ b)) T}
    (hf : x.Presents (fun i => q.extendSecond (U i M.box)) f) :
    ∃ Z, ∃ g : Mor T Z, G.Coker (x.composite q f) g ∧
      x.Presents (fun i => q.second (U i M.box)) (f ≫ₐ g) := by
  refine hx.composite_of_tests q (fun i => U i M.box) hf (fun r ↦ ?_)
  exact hq.exact_second hy (L.edge r) (fun n j => U (s.atTerm r n) j)
    (fun n ↦ posY (s.atTerm r n)) (fun n ↦ cert (s.atTerm r n))
    (fun j ↦ hx.tests (posX j) r)

/-- Positivity after a program in the other variable. -/
theorem Good.positive_second :
    x.Positive (fun i => q.second (U i M.box)) := by
  obtain ⟨_, _, hf⟩ := posX M.box
  obtain ⟨_, hf⟩ := hx.extendSecond q hq.battery hf
  obtain ⟨_, _, _, hg⟩ := hx.composite_coker hy hq U posX posY cert hf
  exact hg.positive

end Seed
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
