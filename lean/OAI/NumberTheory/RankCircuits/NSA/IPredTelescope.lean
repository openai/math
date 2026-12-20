/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

/-!
# Telescope on the internal powerset
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open NSA
set_option synthInstance.maxSize 4096

variable {I : Obj}

namespace IPred

@[internal] def fullP : IPred I := ★(fun _ => True)
@[internal] def emptyP : IPred I := ★(fun _ => False)
@[internal] def plus (i : I) (s : IPred I) : IPred I := ★(fun j => j = i ∨ s j)

@[simp] theorem mem_fullP (i : I) : i ∈ (fullP : IPred I) := by standardize; trivial
@[simp] theorem mem_emptyP (i : I) : i ∉ (emptyP : IPred I) := by standardize; simp
@[simp] theorem mem_plus {s : IPred I} {i j : I} : j ∈ plus i s ↔ j = i ∨ j ∈ s := by
  standardize; rfl

end IPred

open IPred Growth HMeasure

private theorem sum_chain₀ {I : Type*} [LinearOrder I] (f : (I → Prop) → ℝ)
    (s : Finset I) (down : ∀ i j, i < j → j ∈ s → i ∈ s) :
    ∑ j ∈ s, (f (fun i => i = j ∨ i < j) - f (fun i => i < j)) =
      f (fun i => i ∈ s) - f (fun _ => False) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert a s h ih =>
    have e (i) : i ∈ s ↔ i < a :=
      ⟨h i, fun l => Finset.mem_of_mem_insert_of_ne
        (down _ _ l (Finset.mem_insert_self ..)) l.ne⟩
    rw [Finset.sum_insert (by simp [e]), ih (fun i j k m => (e i).mpr (k.trans (h j m)))]
    simp only [Finset.mem_insert,e]
    ring

/-- Evaluate a telescoping sum along initial segments `p j` (indices before j). -/
theorem sum_chain {I : Obj} {G : Scale} [G.Small I]
    (p : I → IPred I) (ir : ∀ i, i ∉ p i)
    (tr : ∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k)
    (tot : ∀ i j, i ∉ p j → j ∉ p i → i = j)
    (f : IPred I → G.R) (lp : Legal p := by legal) (lf : Legal f := by legal) :
    Scale.sum (fun j => f (plus j (p j)) - f (p j)) = f fullP - f emptyP := by
  have := G.small_hFinite I
  obtain ⟨p,rfl⟩ := lp.internal
  obtain ⟨s,hf,he,hs,k⟩ : ∃ s : HFinset (IPred I), fullP ∈ s ∧ emptyP ∈ s ∧
      (∀ i, p i ∈ s ∧ plus i (p i) ∈ s) ∧
      (HFinset.card s : ℝˢ) ≤ (hcard I : ℝˢ) + hcard I + 1 + 1 := by
    standardize with this
    classical
    let := Fintype.ofFinite I
    let q (i : I) := fun j => j = i ∨ p i j
    refine ⟨insert _ (insert _ ((Finset.univ.image p) ∪ (Finset.univ.image q))),
      Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
      fun i => ?_,?_⟩
    · constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_insert_of_mem
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem q (Finset.mem_univ i))
    · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      norm_cast
      apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ _)
      apply (Finset.card_insert_le ..).trans (Nat.succ_le_succ _)
      exact (Finset.card_union_le ..).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have : G.Light s := ⟨by trop only [k, G.small_mod I]⟩
  obtain ⟨g,h⟩ := lf.approxRes_on (count s)
  rw [supp_count] at h

  have e := Scale.sum_approx (f := fun j => f (plus j (p j)) - f (p j))
    (g := fun j => g (plus j (p j)) - g (p j)) (by legal)
    (fun j => by rtrop only [h _ (hs j).1,h _ (hs j).2])
  have z : hsum (fun j => g (plus j (p j)) - g (p j)) = g fullP - g emptyP := by
    standardize with ir tr tot
    rw [FMeasure.eval_count]
    classical
    let r (i j : I) := p j i
    have : IsStrictTotalOrder I r := { irrefl := ir, trans := tr, trichotomous := tot }
    let := linearOrderOfSTO r
    let := Fintype.ofFinite I
    simpa only [Finset.mem_univ] using! sum_chain₀ g Finset.univ (by simp)
  rtrop only [e,z,h _ hf,h _ he]


theorem Scale.sum_nonpos_thru {G g : Scale} (hg : g ≤ G) [g.Small I] [G.Small I]
    (f : I → G.R) (lf : Legal f) (h : ∀ i, f i ≤ₐ[g.v] 0) :
    Scale.sum f ≤ₐ[g.v] 0 := by
  have := G.small_hFinite I
  obtain ⟨a,ha⟩ := lf.approxRes
  have z := Scale.sum_approx (by legal) ha
  have e : hsum a ≤ₐ[g.v] hsum (fun _ : I => 0) :=
    heval_ale _ (g.mod_mass _) (by legal) (by legal) (fun i _ => by rtrop [ha i,h i])
  have : hsum (fun _ : I => 0) = 0 := by standardize; simp
  rtrop



theorem ipred_telescope_thru {G g : Scale} (hg : g ≤ G)
    [g.Small I]
    (μ : IPred I → G.R) (h : ∀ s i, i ∉ s → μ (plus i s) ≤ₐ[g.v] μ s)
    (hμ : Legal μ := by legal) :
    μ fullP ≤ₐ[g.v] μ emptyP := by
  have : G.Small I := Scale.Small.mono (by infer_instance) hg
  obtain ⟨p,ir,tr,tot⟩ : ∃ p : I ⟶ᵢ IPred I, (∀ i, i ∉ p i) ∧
      (∀ i j k, i ∈ p j → j ∈ p k → i ∈ p k) ∧
      ∀ i j, i ∉ p j → j ∉ p i → i = j := by
    standardize
    let : LinearOrder I := WellOrderingRel.isWellOrder.linearOrder
    exact ⟨fun j i => i < j, lt_irrefl, fun _ _ _ => lt_trans,
      fun _ _ a b => le_antisymm (le_of_not_gt b) (le_of_not_gt a)⟩
  have e := Scale.sum_nonpos_thru hg (fun j => μ (plus j (p j)) - μ (p j))
    (by legal) (fun j => by rtrop only [h _ _ (ir j)])
  rw [sum_chain p ir tr tot μ] at e
  rtrop only [e]

theorem ipred_telescope {G : Scale} [G.Small I]
    (μ : IPred I → G.R) (h : ∀ s i, i ∉ s → μ (plus i s) ≤ μ s)
    (hμ : Legal μ := by legal) :
    μ fullP ≤ μ emptyP := by
  have := ipred_telescope_thru (le_refl G) μ
    (fun s i hi => by rtrop only [h s i hi]) hμ
  rtrop only [this]

end OAI.NumberTheory.RankCircuits.NSA
