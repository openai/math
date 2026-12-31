module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays
public import OAI.CategoryTheory.Langlands.ReductionTensor

import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Fill
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.ReturnSlip

/-!
# Secants from payments
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {A B E : FB C} {H W : ℝ} {ι : Type*} [Fintype ι]

/-- Join in a common window. -/
def bids (W : ℝ) (x : ι → Sb (gen C B)) (h : ι → ℝ) : Sb (win W B) :=
  Finset.univ.sup fun j => genTail W (h j) (x j)

lemma gap_bids (x : ι → Sb (gen C B)) {h h' : ι → ℝ}
    (hW : H ≤ W) (hh : ∀ j, h j ≤ H) (hh' : ∀ j, h' j ≤ H) :
    gap (bids W x h') (bids W x h) = gap (bids H x h') (bids H x h) := by
  rw [← Seed.gap_push (monic_up B hW)]
  simp only [bids,push_fin_sup,genTail_up (hh _) hW,genTail_up (hh' _) hW]

variable [LocalCore C]

lemma thick_genTail (x : Sb (gen C B)) (H t : ℝ) :
    thick (genTail H t x) ≤ rk x :=
  (thick_mono (spend_le _ _)).trans (thick_genRed x H)

variable [SemTensor C] [TailTensor C]


lemma Pays.transmit {z : ι → Sb (gen C A)} {m tol : ℝ} {f : ι → ℝ}
    (hp : Pays H (fun j => genRed H (z j)) m f f tol)
    (hf : ∀ j, 0 ≤ f j) (ht : 0 ≤ tol)
    (x : ι → Sb (gen C B)) (y : ι → Sb (gen C E))
    (e : IsoA (A ⊗ₒ B) E)
    (hy : ∀ j, y j = ((gen C).map e.hom).push ((z j).tensor (x j)))
    {h h' : ι → ℝ} (hh : ∀ j, h j ≤ H) (hh' : ∀ j, h' j ≤ H) (hW : H ≤ W) :
    m * gap (bids W x (h' - f)) (bids W x (h - f)) ≤
      gap (bids W y h') (bids W y h) + tol * (∑ j, 2 * rk (x j)) := by
  rw [gap_bids (h := h-f) (h' := h'-f) _ hW (fun j => (sub_le_self _ (hf j)).trans (hh j))
    (fun j => (sub_le_self _ (hf j)).trans (hh' j)), gap_bids _ hW hh hh']
  simp only [bids,hy,genTail_push e.hom_isIso.strictMono,genTail_tensor,← push_fin_sup]
  rw [Seed.gap_push (show ((win H).map e.hom).Monic from ((win H).iso e).hom_monic)]
  have sp (h : ι → ℝ) (hh : ∀ j, h j ≤ H) (j) :
      genTail H ((h-f) j) (x j) = spend (f j) (genTail H (h j) (x j)) :=
    (lower_genTail (hh j) (hf j) _).symm
  simp_rw [sp _ hh, sp _ hh']

  refine (hp B _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) ht))
  rw [two_mul]
  exact add_le_add (thick_genTail ..) (thick_genTail ..)


variable {J : Type*}
open scoped Classical

abbrev Entries (l : ι → Finset J) := Σ i, (l i : Type _)

abbrev rowsZip (l : ι → Finset J) {α : Type*} (x : ι → J → α)
    (p : Entries l) := x p.1 p.2

/-- Join of trays. -/
def manifest (W : ℝ) (l : ι → Finset J) (x : ι → J → Sb (gen C B))
    (β : ℝ) (h : ι → ℝ) (s : Finset ι) :=
  s.sup fun i => (l i).sup fun j => genTail W (β * h i) (x i j)

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma manifest_eq {l : ι → Finset J} {x : ι → J → Sb (gen C B)}
    {β : ℝ} {h : ι → ℝ} {s : Finset ι} {g : Entries l → ℝ}
    (ok : ∀ p, p.1 ∈ s → g p = β * h p.1)
    (bad : ∀ p, p.1 ∉ s → g p ≤ 0) :
    manifest W l x β h s = bids W (rowsZip l x) g := by
  unfold manifest bids
  apply le_antisymm
  · refine Finset.sup_le fun i hi => Finset.sup_le fun j hj => ?_
    rw [← ok ⟨i,j,hj⟩ hi]
    exact Finset.le_sup (f := fun p => genTail W (g p) (rowsZip l x p))
      (Finset.mem_univ (⟨i,j,hj⟩ : Entries l))
  · refine Finset.sup_le fun p _ => ?_
    by_cases h : p.1 ∈ s

    · rw [ok p h]
      exact Finset.le_sup_of_le h (Finset.le_sup_of_le p.2.2 le_rfl)
    · rw [genTail_nonpos _ (bad p h)]
      exact bot_le

/-- Total weight of the entries. -/
def tonnage (l : ι → Finset J) (x : ι → J → Sb (gen C B)) :=
  ∑ p, 2 * rk (rowsZip l x p)

lemma Pays.manifests {l : ι → Finset J} {z : ι → J → Sb (gen C A)}
    {β m tol : ℝ} {fee : ι → ℝ}
    (hp : Pays H (fun p => genRed H (rowsZip l z p)) m
      (fun p => β * fee p.1) (fun p => β * fee p.1) tol)
    (hf : ∀ i, 0 ≤ β * fee i) (ht : 0 ≤ tol)
    (x : ι → J → Sb (gen C B)) (y : ι → J → Sb (gen C E))
    (e : IsoA (A ⊗ₒ B) E)
    (hy : ∀ i j, y i j = ((gen C).map e.hom).push ((z i j).tensor (x i j)))
    {h : ι → ℝ} (hh : ∀ i, β * h i ≤ H) (hH : 0 ≤ H) (hW : H ≤ W) (s t : Finset ι) :
    m * gap (manifest W l x β (h-fee) s) (manifest W l x β (h-fee) t) ≤
      gap (manifest W l y β h s) (manifest W l y β h t) + tol * tonnage l x := by
  let g (s : Finset ι) (p : Entries l) := if p.1 ∈ s then β * h p.1 else 0
  let f (p : Entries l) := β * fee p.1

  have hg s p : g s p ≤ H := by unfold g; split; exact hh _; exact hH
  have hx s : manifest W l x β (h-fee) s = bids W (rowsZip l x) (g s - f) :=
    manifest_eq (fun p hp => by simp [g,f,hp,mul_sub])
      (fun p hp => by simp [g,f,hp,hf])
  have hy' s : manifest W l y β h s = bids W (rowsZip l y) (g s) :=
    manifest_eq (fun _ hp => ite_eq_left hp) (fun _ hp => (ite_eq_right hp).le)
  rw [hx,hx,hy',hy']
  exact hp.transmit (fun _ => hf _) ht _ _ e (fun _ => hy _ _) (hg t) (hg s) hW

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
