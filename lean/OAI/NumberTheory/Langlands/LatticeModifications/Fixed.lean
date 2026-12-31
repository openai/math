module

public import OAI.NumberTheory.Langlands.Diagonals
public import OAI.NumberTheory.Langlands.LatticeModifications.Chain
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicLevels
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.AG.Equiv

/-!
# Split input and fixed chains

We use the lattice space itself in rank one as classifying the diagonal torus.
-/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space


variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)}

namespace Step

/-- Subset selected in Grassmannian coordinates (as a quotient). -/
@[expose] def grSet (s : Step n E) (I : s.Idx) :=
  if s.down then I.1 else I.1ᶜ

lemma grSet_card (s : Step n E) (I : s.Idx) : (s.grSet I).card = s.grRank := by
  unfold grSet grRank
  split
  · exact I.2
  · simp [Finset.card_compl, I.2]

namespace Idxs

def depth (a : Idxs w) : ℕ → E → Fin n → ℤ :=
  fun i => a.exists_exponents.choose ⟨min i w.length, Nat.lt_succ_of_le (min_le_right ..)⟩

lemma depth_spec (a : Idxs w) : a.Exponents (fun i => a.depth i) := by
  convert a.exists_exponents.choose_spec using 1
  funext i
  simp [depth, min_eq_left (Nat.lt_succ_iff.mp i.2)]

@[simp] lemma depth_zero (a : Idxs w) : a.depth 0 = 0 :=
  funext fun _ => funext fun _ => a.depth_spec.zero ..

lemma depth_succ (a : Idxs w) (i : ℕ) (hi : i < w.length) :
    a.depth (i + 1) = a.depth i + w[i].delta (a ⟨i,hi⟩).1 :=
  funext fun _ => funext fun _ => a.depth_spec.succ ⟨i,hi⟩ ..

/-- Exponents at the endpoint. -/
@[expose] def wt (a : Idxs w) : E → Fin n → ℤ := a.depth w.length

lemma depth_last (a : Idxs w) (i : ℕ) (hi : w.length ≤ i) : a.depth i = a.wt := by
  simp [wt, depth, min_eq_right hi]

end Idxs
end Step

namespace Fix

open Step

variable (p n E) in
abbrev Lines := Lats p 1 (E × Fin n)

section

variable {R S : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
  [CommRing S] [ZeroCast S p] [PerfectRing S p]
  (D : E → Fin n → ℤ) (L : Lines p n E R)

@[expose] def twistLines : Lines p n E R :=
  fun i => shrinkBy (D i.1 i.2) (L i)

lemma twistLines_zero : twistLines 0 L = L := funext fun _ => shrinkBy_zero _

@[expose] def split : Lats p n E R :=
  fun e => Lat.diag (fun i => twistLines D L (e,i))

lemma split_zero (e : E) :
    split 0 L e = Lat.diag (fun i => L (e,i)) := by
  rw [split, twistLines_zero]

lemma split_map (f : R →+* S) :
    split D (Lats.map f L) = Lats.map f (split D L) := by
  funext e
  simp [split, twistLines, Lat.map_diag]

lemma modify_split (s : Step n E) (I : s.Idx) :
    Lats.modify (split D L) s (Lat.redPoint _ _ (s.grSet_card I)) =
      split (D + s.delta I.1) L := by
  funext e
  by_cases h : e = s.factor
  · subst e
    suffices eq :
        (split D L s.factor).modify (Lat.redPoint _ _ (s.grSet_card I)) =
          shrinkBy s.grShift (split (D + s.delta I.1) L s.factor) by
      erw [← Lats.modify_factor] at eq
      simpa only [← shrinkBy_add, neg_add_cancel, shrinkBy_zero] using
        congrArg (shrinkBy (-s.grShift)) eq
    unfold split
    rw [Lat.shrink_diag]
    apply Lat.modify_diag
    intro i
    cases hd : s.down <;> by_cases hi : i ∈ I.1 <;>
      simp [twistLines, grSet, hd, hi, delta, grShift, ← shrinkBy_add, add_comm]
  · erw [Lats.modify_other _ h]
    simp [split, twistLines, delta, Ne.symm h]

lemma split_edge (s : Step n E) (I : s.Idx) :
    Lats.Edge s (split D L) (split (D + s.delta I.1) L) := by
  rw [← modify_split]
  exact Lats.edge_modify _

@[expose] def splitChain (a : Idxs w) : Chain p w R where
  src := split 0 L
  tgt := split a.wt L
  v i := split (a.depth i) L
  v_zero := by rw [Idxs.depth_zero]
  v_last i hi := by rw [Idxs.depth_last _ _ hi]
  edge i hi := by rw [Idxs.depth_succ _ _ hi]; exact split_edge ..

end

variable (p k n E) in
abbrev torus := latSpace p k 1 (E × Fin n)

variable [Finite E]
  {A : CommAlgCat.{0} k} [PerfectRing A p]

private lemma mk {Y : Space k} [Zariski Y]
    (f : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], Lines p n E A → Y A)
    (hf : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (φ : A ⟶ B) (x : Lines p n E A), f (Lats.map φ.hom.toRingHom x) = Y.map φ (f x)) :
    ∃ F : torus p k n E ⟶ Y, ∀ (A : CommAlgCat.{0} k) [PerfectRing A p]
      (x : Lines p n E A), F.app (Lats.pt x) = f x := by
  let e (A : CommAlgCat.{0} k) [PerfectRing A p] :
      Lines p n E A ≃ torus p k n E A :=
    .ofBijective Lats.pt Lats.pt_bijective
  refine ⟨PerfectLocal.lift p (fun x => f ((e _).symm x)) ?_, ?_⟩
  · intro S T _ _ φ x
    obtain ⟨L, rfl⟩ := (e S).surjective x
    have eq : (torus p k n E).map φ ((e S) L) = e T (Lats.map φ.hom.toRingHom L) :=
      (Lats.pt_map ..).symm
    rw [eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hf]
  · intro S _ x
    rw [PerfectLocal.lift_app]
    exact congrArg f ((e S).symm_apply_apply x)

variable (p k) in
private theorem sum_exists (D : E → Fin n → ℤ) :
    ∃ F : torus p k n E ⟶ latSpace p k n E, ∀ (A : CommAlgCat.{0} k) [PerfectRing A p]
      (x : Lines p n E A), F.app (Lats.pt x) = Lats.pt (split D x) :=
  mk _ (by intros; rw [split_map, Lats.pt_map])

variable (p k) in
def splitMap (D : E → Fin n → ℤ) : torus p k n E ⟶ latSpace p k n E :=
  (sum_exists p k D).choose

lemma splitMap_pt (D : E → Fin n → ℤ) (x : Lines p n E A) :
    (splitMap p k D).app (Lats.pt x) = Lats.pt (split D x) :=
  (sum_exists p k D).choose_spec A x

variable (p k n E) in
abbrev input := splitMap p k (0 : E → Fin n → ℤ)

variable (p k) in
private theorem chain_exists (a : Idxs w) :
    ∃ F : torus p k n E ⟶ chain p k w, ∀ (A : CommAlgCat.{0} k) [PerfectRing A p]
      (x : Lines p n E A), F.app (Lats.pt x) = (splitChain x a).pt :=
  mk _ (by
    intro S T _ _ φ x
    refine chain.ext fun i => ?_
    change Lats.pt (split _ _) = (latSpace p k n E).map φ (Lats.pt (split _ _))
    rw [split_map, Lats.pt_map])

variable (p k) in
/-- The fixed chain for a given index. -/
def fixedChain (a : Idxs w) : torus p k n E ⟶ chain p k w :=
  (chain_exists p k a).choose

lemma fixedChain_pt (a : Idxs w) (x : Lines p n E A) :
    (fixedChain p k a).app (Lats.pt x) = (splitChain x a).pt :=
  (chain_exists p k a).choose_spec A x

lemma fixedChain_vertex (a : Idxs w) (i : ℕ) :
    fixedChain p k a ≫ chain.vertex p k w i = splitMap p k (a.depth i) := by
  apply PerfectLocal.hom_ext p
  intro S _ x
  obtain ⟨L, rfl⟩ := Lats.pt_bijective.surjective x
  rw [comp_app, fixedChain_pt, splitMap_pt]
  rfl

lemma fixedChain_src (a : Idxs w) :
    fixedChain p k a ≫ chain.src p k w = input p k n E := by
  rw [← chain.vertex_zero, fixedChain_vertex, Idxs.depth_zero]

lemma fixedChain_tgt (a : Idxs w) :
    fixedChain p k a ≫ chain.tgt p k w = splitMap p k a.wt := by
  rw [← chain.vertex_length, fixedChain_vertex]
  rfl

end Fix
end OAI.NumberTheory.Langlands.LatticeModifications
