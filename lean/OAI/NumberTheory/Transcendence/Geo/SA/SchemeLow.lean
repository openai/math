module

public import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
public import OAI.NumberTheory.Transcendence.Geo.Affine.Low
public import OAI.NumberTheory.Transcendence.Lefschetz.An

/-! # Semialgebraic simplices in schemes

We can use semialgebraic singular simplices for finite-type
analytifications. If this is done over the algebraic numbers, the image
of each such simplex has small algebraic dimension (`SA.low`). This
gives us a handle on small-support properties of Betti classes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Geo.SA

open Betti

variable {X S : Scheme.{0}} {n : ℕ}


lemma low_subset [QE] {D : Set (Fin n → ℝ)} {f : D → X.pt ℂ} (h : SA ∅ f) :
    X.Low (Set.range (fun z => (f z).support)) n := by
  intro m hm a
  let e := fun z => ((f z).evalOs.comp (X.germOs ⊤ (f z).support trivial)).toIntAlgHom
  have hae : SA ∅ (fun z i => e z (a i)) := by
    refine pi fun i => (h.rawOf ⊤ (a i)).congr fun z => ?_
    rw [Scheme.pt.eval_def, X.rawOf_apply (a i) trivial]
    rfl
  obtain ⟨p,hp,he⟩ := hae.relation (by simpa using hm)
  refine ⟨p,hp,?_⟩
  rintro _ ⟨z,rfl⟩ hy
  have hu : IsUnit (e z (MvPolynomial.aeval a p)) :=
    ((X.mem_basicOpen_top ..).mp hy).map (f z).evalOs
  rw [MvPolynomial.comp_aeval_apply, he] at hu
  exact hu.ne_zero rfl

/-- Global functions satisfy polynomial relations on a semialgebraic
simplex. The coefficients can be taken integral. No assumptions on X. -/
lemma low [QE] {f : simplex n → X.pt ℂ} (h : SA ∅ f) :
    X.Low (Set.range (fun x => (f x).support)) n := by
  let u : (Fin n → ℝ) → Fin (n+1) → ℝ :=
    fun z => Fin.cons (1 - ∑ i, z i) z
  let D := u ⁻¹' barycentricSimplex _
  let g : D → simplex n := fun z => ⟨u z.val,z.property⟩
  have hg : SA ∅ g := by unfold g u; sadef
  apply (low_subset (h.comp hg)).subset
  rintro _ ⟨x,rfl⟩
  have h0 : 1 - ∑ i, Fin.tail x.val i = x.val 0 :=
    sub_eq_iff_eq_add.mpr (by simpa [Fin.sum_univ_succ] using! x.property.2.symm)
  have hx : u (Fin.tail x.val) = x.val := by dsimp only [u]; rw [h0, Fin.cons_self_tail]
  let z : D := ⟨Fin.tail x.val, show u _ ∈ barycentricSimplex _ from hx.symm ▸ x.property⟩
  exact ⟨z, congrArg (fun x => (f x).support) (show g z = x from Subtype.ext hx)⟩

section Diagram

variable {k : Set ℝ}

/-- Functor to semialgebraic test spaces of complex points. -/
@[implicit_reducible]
def anTest (k : Set ℝ) (s : S.pt ℂ) : SFT S ⥤ Test where
  obj A := test k (A.pt s)
  map f := testHom ((SFT.anFunctor s).map f).hom (sft_pt f)
  map_id _ := Test.Hom.ext (congrArg TopCat.Hom.hom ((SFT.anFunctor s).map_id _))
  map_comp _ _ := Test.Hom.ext (congrArg TopCat.Hom.hom ((SFT.anFunctor s).map_comp _ _))

lemma anTest_forget (k : Set ℝ) (s : S.pt ℂ) :
    anTest k s ⋙ Test.forget = SFT.anFunctor s := rfl

lemma anTest_good [SATopology] {s : S.pt ℂ} (hs : Const k s) (A : SFT S) :
    ((anTest k s).obj A).Good :=
  have := an_space A.π hs
  test_good _ _

/-! Typeclass bridges to a defeq presentation of analytic spaces. -/

instance (s : S.pt ℂ) (A : SFT S) : SACoord ((SFT.anFunctor s).obj A) :=
  inferInstanceAs (SACoord (A.pt s))

instance (s : S.pt ℂ) (A : SFT S) [h : SASpace k (A.pt s)] :
    SASpace k ((SFT.anFunctor s).obj A) := h

@[sadef]
lemma anFunctor_map (s : S.pt ℂ) {A B : SFT S} (f : A ⟶ B) :
    SA k ((SFT.anFunctor s).map f) :=
  sft_pt f

end Diagram

end OAI.NumberTheory.Transcendence.Geo.SA
