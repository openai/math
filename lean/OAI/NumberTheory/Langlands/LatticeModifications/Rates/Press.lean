module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vox
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.Lab.Pack
public import OAI.NumberTheory.Langlands.Pivot

/-!
# Shape of stock masks

The installation data (`Press`) do not mention localizations, and
in particular can be common across donor primes. At a scalar
evaluation (`Vox`), we give the actual mask in terms of

* the preparation: one morphism (the code gate followed by a
  projector),
* the cuts to mask out, one **generic** cut per bank to be masked.

Thus on *any* window, the kernel is prescribed. It involves
reduction of the sum of cylinder cuts (individual bank cuts times
the spectator factors).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
open scoped Ac

variable {K : LabelKit} {ι : Type} [Fintype ι]
variable (input : Lab K) (bank : Option ι → Lab K)

/-- Layout and the prescription for preparation. -/
structure Press where
  pad : Lab K
  rest : Lab K
  gate : Lab.Gate input (((Lab.pack bank).prod pad).prod rest)
  workCoeff : ℝ
  padCoeff : ℝ
  lo : ℝ
  hi : ℝ

namespace Press

open CategoryTheory.Langlands

variable {input bank} (M : Press input bank)

abbrev out : Lab K := ((Lab.pack bank).prod M.pad).prod M.rest
def keep : Set ℝ := Set.Icc M.lo M.hi

/-- Peel out one bank in the work register. -/
def outlet (B : Option ι → Lab K) (i : ι) :
    Lab.Gate (Lab.pack B)
      ((B (some i)).prod (Lab.pack fun j : PivotTail (some i) => B j)) :=
  ((Lab.Parts.pack B).exists_pivot_gate (some i) (.pack _)).choose

lemma pivot_outlet (B : Option ι → Lab K) (i : ι) :
    (Lab.Parts.pack B).Pivot (some i) (.pack _) (outlet B i) :=
  ((Lab.Parts.pack B).exists_pivot_gate (some i) (.pack _)).choose_spec

abbrev comp (i : ι) : Lab K :=
  ((Lab.pack fun j : PivotTail (some i) => bank j).prod M.pad).prod M.rest

def parts (i : ι) : Lab.Gate M.out ((bank (some i)).prod (M.comp i)) :=
  ((((outlet bank i).prod (.refl M.pad)).trans (.assoc ..)).prod
    (.refl M.rest)).trans (.assoc ..)

variable [GenericKit.{0}] {A : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  (D : Vox A p C)

abbrev Prep := Mor (D.wire input) (D.wire M.out)

/-- Cuts to excise. Not masking bank `none`. -/
abbrev Cuts (_M : Press input bank) (D : Vox A p C) :=
  ∀ i : ι, D.cuts (bank (some i))

variable {D} (g : M.Prep D) (k : M.Cuts D)

/-- Cylinder: act by parts gate in reverse on the product cut. -/
def cylinder (i : ι) : D.cuts M.out :=
  D.weave.act (M.parts i).symm (D.weave.mul (k i) ⊤)

/-- Denominator cut. -/
def denom : D.cuts M.out := Finset.univ.sup (M.cylinder k)

/-- Quotient by the saturated denominator. -/
structure Release where
  target : FB C
  map : Mor (D.wire M.out) target
  epi : map.StrictEpi
  ker : ((gen C).map map).ker = M.denom k

instance : Nonempty (Release M k) := by
  obtain ⟨_,_,_,_,h,t⟩ := gen_lift_cut (M.denom k)
  exact ⟨_, _, h.epi, h.gen.exact.range.symm.trans t⟩

def release : Release M k := Classical.ofNonempty

abbrev target := (M.release k).target

/-- The actual window-independent mask morphism. -/
def mask : Mor (D.wire input) (M.target k) :=
  g ≫ₐ (M.release k).map

theorem ker_mask : ((gen C).map (M.mask g k)).ker =
    ((gen C).map g).pull (M.denom k) := by
  rw [mask, AF.map_seq, Mor.ker_seq, Release.ker]

theorem ker_mask_win (d : ℝ) : ((win d).map (M.mask g k)).ker =
    ((win d).map g).pull (genRed d (M.denom k)) := by
  rw [mask, AF.map_seq, Mor.ker_seq, ← genRed_ker (M.release k).epi, Release.ker]

end Press
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
