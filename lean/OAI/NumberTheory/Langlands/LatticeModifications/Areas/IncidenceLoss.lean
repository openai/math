module

public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset

/-!
# Sections on products of projective spaces; vanishing along incidence Proposition incidence. We use adapted coordinates as in
the manuscript (v itself as one of the coordinates).

Definitions by standard multi-homogeneous charts:

* On the patch inverting one coordinate per factor, the sections
  are the degree b part of the polynomial ring with those variables
  inverted. We take Laurent polynomials literally, as finitely supported
  coefficient vectors indexed by signed exponents. Thus on pairwise
  overlaps (invert both sets of coordinates), restriction just retains
  the vector. Compatible families are exactly a common vector in all
  the patches.
* Vanishing along the coordinate hyperplane to order r means, on
  each patch, membership in the submodule times the r-th power of
  the coordinate ideal. I.e., being the coordinate power times
  a section in degree b-r there (using that the patch pivot is
  invertible).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Areas

open Module

variable (k : Type) [Field k] {H : Type} (d : H → ℕ) (b : H → ℤ)

abbrev Coord (h : H) := Option (Fin (d h))
abbrev Exp := (h : H) → Coord d h → ℤ

/-- Multi-homogeneous Laurent patch. -/
def patch (j : (h : H) → Coord d h) : Submodule k (Exp d →₀ k) :=
  Finsupp.supported k k {e | ∀ h,
    ∑ i, e h i = b h ∧ ∀ i ≠ j h, 0 ≤ e h i}

/-- Global sections of O(b). -/
def sections := ⨅ j, patch k d b j

def forms : Set (Exp d) :=
  {e | ∀ h, ∑ i, e h i = b h ∧ ∀ i, 0 ≤ e h i}

lemma sections_eq (hd : ∀ h, 0 < d h) :
    sections k d b = Finsupp.supported k k (forms d b) := by
  ext x
  simp only [sections,patch,Submodule.mem_iInf,Finsupp.mem_supported]
  constructor
  · intro hx e he h
    obtain ⟨a,p⟩ := hx (fun _ => none) he h
    refine ⟨a,?_⟩
    rintro (_|i)
    · exact (hx (fun l => some ⟨0,hd l⟩) he h).2 _ (by simp)
    · exact p _ (by simp)
  · exact fun hx j e he h => ⟨(hx he h).1,fun i _ => (hx he h).2 i⟩

section Counts

variable (α : Type) [Fintype α] (n : ℕ)

/-- Stars and bars sets. -/
def Stars := {f : α → ℕ // ∑ i, f i = n}

open Classical in
def starsSym : Stars α n ≃ Sym α n :=
  (Sym.equivNatSum α n |>.trans (Finsupp.equivFunOnFinite.subtypeEquiv
    (fun f => by rw [Finsupp.sum_fintype _ _ (by simp)]; rfl))).symm

instance : Fintype (Stars α n) := by
  classical
  exact Fintype.ofEquiv _ (starsSym α n).symm

lemma card_stars (h : 0 < Fintype.card α) :
    Fintype.card (Stars α n) = (n + Fintype.card α - 1).choose (Fintype.card α - 1) := by
  classical
  rw [Fintype.card_congr (starsSym ..), Sym.card_sym_eq_choose,add_comm, ← Nat.choose_symm (by omega)]
  congr 1
  omega


variable (a : H → ℕ)

def starsForms : ((h : H) → Stars (Coord d h) (a h)) ≃ forms d (fun h => a h) where
  toFun f := ⟨fun h i => (f h).1 i, fun h =>
    ⟨by simp [← Nat.cast_sum,(f h).property],fun _ => Int.natCast_nonneg _⟩⟩
  invFun e h := ⟨fun i => (e.val h i).toNat, by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    refine Eq.trans ?_ (e.property h).1
    exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg ((e.property h).2 _)⟩
  left_inv _ := funext fun _ => Subtype.ext (funext fun _ => Int.toNat_natCast _)
  right_inv e := Subtype.ext (funext fun h => funext fun i =>
    Int.toNat_of_nonneg ((e.property h).2 _))

lemma sections_count [Fintype H] (hd : ∀ h, 0 < d h) :
    Module.Finite k (sections k d (fun h => a h)) ∧
    finrank k (sections k d (fun h => a h)) =
      ∏ h, (a h + d h).choose (d h) := by
  classical
  rw [sections_eq k d _ hd]
  let e := (Finsupp.supportedEquivFinsupp (M:=k) (R:=k) _).trans
    (Finsupp.domLCongr (starsForms d a).symm)
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq,finrank_finsupp,Fintype.card_pi,finrank_self,mul_one]
  exact Finset.prod_congr rfl fun i _ => by
    rw [card_stars _ _ (by simp [Coord])]
    simp [Coord,← add_assoc]

end Counts

lemma sections_bot {h : H} (hd : ∀ h, 0 < d h) (hb : b h < 0) :
    sections k d b = ⊥ := by
  rw [sections_eq k d b hd]
  apply bot_unique
  intro x hx
  apply Finsupp.ext
  intro e
  exact (Finsupp.mem_supported' k _).mp hx e fun he =>
    not_le.mpr hb ((he h).1 ▸ Finset.sum_nonneg (fun _ _ => (he h).2 _))

namespace Incidence

variable (m : ℕ) (b : ℤ) (r : ℕ)

/-- One projective space, dimension m. -/
abbrev sections1 := sections k (fun _ : Unit => m) (fun _ => b)

abbrev Laurent := Exp (fun _ : Unit => m) →₀ k

/-- Multiply by v^r; v is the 'none' coordinate. -/
def shift : Laurent k m ≃ₗ[k] Laurent k m :=
  Finsupp.domLCongr (Equiv.addRight fun _ i => if i = none then r else 0)

/-- Vanishing to order r along v=0, patchwise. In homogeneous Laurent
coordinates division by v^r is the negative shift. -/
def vanish : Submodule k (sections1 k m b) :=
  ⨅ j, (patch k (fun _ : Unit => m) (fun _ => b-r) j).comap
    ((shift k m r).symm.toLinearMap.comp (sections1 k m b).subtype)

lemma mem_vanish (x : sections1 k m b) :
    x ∈ vanish k m b r ↔ (shift k m r).symm x ∈ sections1 k m (b-r) := by
  rw [vanish,Submodule.mem_iInf]
  symm; exact Submodule.mem_iInf _


lemma shift_mem (x : Laurent k m) (hx : x ∈ sections1 k m (b-r)) :
    shift k m r x ∈ sections1 k m b := by
  let v : Exp (fun _ : Unit => m) := fun _ i => if i = none then r else 0
  simp only [sections1,sections,patch, Submodule.mem_iInf,Finsupp.mem_supported'] at hx ⊢
  intro j e
  obtain ⟨e,rfl⟩ := (Equiv.addRight v).surjective e
  intro he
  change (Finsupp.domLCongr (R:=k) (Equiv.addRight v)) x _ = _
  rw [Finsupp.domLCongr_apply]
  simp only [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]
  apply hx j e
  intro hm
  apply he
  intro h
  obtain ⟨e₁,e₂⟩ := hm h
  constructor
  · change ∑ i, (e h i + v h i) = b
    rw [Finset.sum_add_distrib,e₁]
    simp [v]
  · exact fun i hi => add_nonneg (e₂ i hi) (show 0 ≤ v h i by unfold v; split <;> omega)

/-- Divide by v^r. -/
def divide : vanish k m b r ≃ₗ[k] sections1 k m (b-r) where
  toFun x := ⟨(shift k m r).symm x.val.val, (mem_vanish ..).mp x.property⟩
  invFun x := ⟨⟨shift k m r x,shift_mem k m b r _ x.property⟩, by
    rw [mem_vanish]
    change (shift k m r).symm (shift k m r x) ∈ _
    rw [LinearEquiv.symm_apply_apply]
    exact x.property⟩
  left_inv _ := Subtype.ext (Subtype.ext (LinearEquiv.apply_symm_apply ..))
  right_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply ..)
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smul ..)

lemma sections1_count (hm : 0 < m) (a : ℕ) :
    Module.Finite k (sections1 k m a) ∧ finrank k (sections1 k m a) = (a+m).choose m := by
  simpa using sections_count k (fun _ : Unit => m) (fun _ => a) (fun _ => hm)

lemma sections1_neg (hm : 0 < m) (hb : b < 0) :
    finrank k (sections1 k m b) = 0 := by
  have : sections1 k m b = ⊥ := sections_bot k _ _ (h:=()) (fun _ => hm) hb
  rw [this]; simp

/-- Proposition incidence (also intro count). n = m+1. -/
theorem loss (hm : 0 < m) (a r : ℕ) :
    let kept := if r ≤ a then (a-r+m).choose m else 0
    finrank k (sections1 k m a) = (a+m).choose m ∧
    finrank k (vanish k m a r) = kept := by
  intro kept
  have e : finrank k (vanish k m a r) = kept := by
    rw [(divide k m a r).finrank_eq]
    unfold kept
    split
    · next h =>
      rw [← Int.ofNat_sub h]
      exact (sections1_count k m hm _).2
    · exact sections1_neg _ _ _ hm (by omega)
  exact ⟨(sections1_count k m hm a).2,e⟩

/-- Existence of the coordinates used to state loss. -/
lemma adapted {E : Type} [AddCommGroup E] [Module k E] [Module.Finite k E]
    (he : finrank k E = m+1) {v : E} (hv : v ≠ 0) :
    ∃ c : Basis (Option (Fin m)) k E, c none = v := by
  have h : LinearIndepOn k id {v} := (linearIndepOn_singleton_iff _).mpr hv
  let i : h.extend (Set.subset_univ _) := ⟨v,Basis.subset_extend h rfl⟩
  let e : h.extend (Set.subset_univ _) ≃ Option (Fin m) :=
    ((Basis.extend h).indexEquiv (finBasis k E)).trans
      (Fintype.equivOfCardEq (by simp [he]))
  refine ⟨(Basis.extend h).reindex (e.trans (Equiv.swap (e i) none)), ?_⟩
  rw [Basis.reindex_apply,Equiv.symm_trans_apply,Equiv.symm_swap,
    Equiv.swap_apply_right,Equiv.symm_apply_apply,Basis.extend_apply_self]

end Incidence
end OAI.NumberTheory.Langlands.LatticeModifications.Areas
