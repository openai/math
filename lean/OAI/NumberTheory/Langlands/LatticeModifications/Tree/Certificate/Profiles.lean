module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Subobjects
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate.Vectors
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Converting generalized relations to ordinary finite columns and back
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} {I J M : Type} [Finite I] [Finite J] {A B Y : V}

@[simp] lemma incl_matrix (r : M → Mor A B) (m : I → M) (i) :
    bipro.incl (fun _ => A) i ≫ₐ matrix r m = r (m i) :=
  bipro.incl_desc ..

lemma gather_matrix (r : M → Mor A B) {m : I → M} {d : Finset M} {f : I → d}
    (h : ∀ i, m i = f i) :
    gather A f ≫ₐ matrix r ((↑) : d → M) = matrix r m := by
  apply bipro.ext_out
  intro i
  simp [gather, h]

def Represents (v : Vec M Y A) (m : I → M) (p : Mor Y (Wires I A)) :=
  ∀ ⦃B⦄ (r : M → Mor A B), dot r v = p ≫ₐ matrix r m

lemma profile_of (m : I → M) (p : Mor Y (Wires I A)) :
    ∃ v, Represents v m p := by
  let := Fintype.ofFinite I
  refine ⟨∑ i, Finsupp.single (m i) (p ≫ₐ bipro.proj (fun _ => A) i), ?_⟩
  intro B r
  simp only [map_sum, dot_single, Mor.seq_assoc, ← Mor.seq_sum]
  rfl

lemma represents_some (v : Vec M Y A) :
    ∃ (I : Type) (_ : Finite I) (m : I → M) (p : Mor Y (Wires I A)), Represents v m p := by
  refine ⟨v.support, inferInstance, (↑), ∑ i, v i.val ≫ₐ bipro.incl (fun _ => A) i, ?_⟩
  intro B r
  change ∑ m ∈ v.support, v m ≫ₐ r m = _
  simp only [Mor.sum_seq, Mor.seq_assoc, incl_matrix]
  exact (v.support.sum_attach (fun m => v m ≫ₐ r m)).symm

open Filter

lemma eventually_folds (m : I → M) :
    ∀ᶠ d : Finset M in atTop, ∃ f : I → d, ∀ i, m i = f i := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_ge_atTop (Finset.univ.image m)] with d h
  exact ⟨fun i => ⟨m i, h (by simp)⟩, fun _ => rfl⟩

open Classical in
def multiples (A : V) (d : Finset M) (m : M) : Mor A (Wires d A) :=
  if h : m ∈ d then bipro.incl (fun _ => A) ⟨m,h⟩ else 0

lemma multiples_matrix {N : Type} {j : N → M}
    {n : I → N} {d : Finset M} {f : I → d} (h : ∀ i, j (n i) = f i) :
    matrix (fun y => multiples A d (j y)) n = gather A f := by
  apply bipro.ext_out
  intro i
  simp [multiples, gather, h]

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
