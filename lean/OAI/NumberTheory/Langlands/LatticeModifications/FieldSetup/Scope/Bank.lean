module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Purse
import OAI.NumberTheory.Langlands.Plaques.WeightFixed

/-!
# Completeness and density for wallet weights

The closed `bank` here is the subspace of fixed-level weights (in
the possibly incomplete space of weights). It is complete. By
`Bank.dense` the finite mint weights suffice to test readings; by
`Bank.display` the same holds with supports confined to a single
plaque.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Topology.Langlands

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p)

def bank : Submodule ℂ l.Weight where
  carrier := {w | l.Bank w}
  zero_mem' _ _ := map_zero _
  add_mem' := by
    intro u v hu hv j hj
    exact (map_add _ _ _).trans (congrArg₂ _ (hu j hj) (hv j hj))
  smul_mem' := by
    intro c u hu j hj
    exact (map_smul _ _ _).trans (congrArg _ (hu j hj))

variable {l} {u v : l.Weight}

lemma mem_bank : u ∈ l.bank ↔ l.Bank u := Iff.rfl

lemma Bank.zero (l : S.Scope p) : l.Bank 0 := l.bank.zero_mem

lemma Bank.add (hu : l.Bank u) (hv : l.Bank v) : l.Bank (u+v) :=
  l.bank.add_mem hu hv

lemma Bank.smul (hu : l.Bank u) (c : ℂ) : l.Bank (c • u) :=
  l.bank.smul_mem c hu

lemma Gap.of_shift {Ω δ}
    (h : ∀ x ∈ Ω, ∀ d, ‖u.val d - v.val (l.geometry.shift d x)‖ ≤ δ) :
    l.Gap u v Ω δ :=
  fun z => h (z.g ()) z.mem _

private lemma bank_eq (l : S.Scope p) :
    letI := l.action
    l.bank = l.labels.weightsFixed (J.unit ..) := by
  let := l.action
  ext w
  exact (l.labels.mem_weightsFixed _).symm

variable [HaveLocale]

lemma isComplete_bank (l : S.Scope p) : IsComplete {w | l.Bank w} := by
  let := l.action
  have co : IsCO ((J.unit ..) : Subgroup l.J) := J.Valid.co
  change IsComplete (l.bank : Set l.Weight)
  have e : Isometry l.labels.weights.subtype := fun _ _ => rfl
  apply e.isUniformInducing.isComplete_iff.mp
  change IsComplete (l.bank.map l.labels.weights.subtype : Set (Plaques.BFun (AutoSpace S.n F)))
  rw [bank_eq, l.labels.fixed_in_ambient _ co.isCompact co.mem_nhds]
  exact (Submodule.isClosed_topologicalClosure _).isComplete

lemma chip_bank {U} (h : l.Till U) : l.Bank (l.chip U h) := by
  let := l.action
  rw [← mem_bank, bank_eq]
  exact l.labels.chip_fixed _ _ h.2

lemma Mint.bank (h : l.Mint u) : l.Bank u := by
  obtain ⟨_, _, hm, _, rfl⟩ := h
  exact l.bank.sum_mem fun i _ => (chip_bank (hm i)).smul _

lemma Mint.zero : l.Mint 0 :=
  ⟨0, Fin.elim0, (fun i => Fin.elim0 i), Fin.elim0, by simp⟩

lemma Bank.span (h : l.Bank u) :
    u ∈ (Submodule.span ℂ {x | ∃ U h, x = l.chip U h}).topologicalClosure := by
  let := l.action
  rw [← mem_bank, bank_eq, l.labels.weightsFixed_eq _ J.Valid.co.isCompact] at h
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_) h
  rintro _ ⟨U, h, f, rfl⟩
  exact ⟨U, ⟨(l.geometry_OK.matches.small U).mp h, f⟩, rfl⟩

lemma Bank.dense (h : l.Bank u) : u ∈ closure {w | l.Mint w} := by
  refine closure_mono (s := (Submodule.span ℂ {x | ∃ U h, x = l.chip U h} :
    Submodule ℂ l.Weight)) ?_ ?_
  case refine_2 => exact h.span
  intro w hw
  obtain ⟨f, t, K, _, rfl⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hw
  let e := (Fintype.equivFin t).symm
  rw [← Finset.sum_attach, Finset.attach_eq_univ, ← e.sum_comp (fun x : t => f x • x.val)]
  choose U h f' using fun i => K (e i).property
  exact ⟨_, U, h, fun i => f (e i), Finset.sum_congr rfl fun i _ => congrArg _ (f' i)⟩

def Display (l : S.Scope p) (U : Set (AutoSpace S.n F)) (u : l.Weight) :=
  ∃ V, V ⊆ U ∧ ∃ (h : l.Till V) (c : ℂ), u = c • l.chip V h

variable {U V : Set (AutoSpace S.n F)}

lemma Display.bank (h : l.Display U u) : l.Bank u := by
  obtain ⟨_, _, k, _, rfl⟩ := h
  exact (chip_bank k).smul _

omit [HaveLocale] in
lemma Till.inter (h : l.Till U) (k : l.Till V) : l.Till (U ∩ V) := by
  let := l.action
  exact ⟨h.1.inter k.1.1, fun j hj => by rw [Set.preimage_inter, h.2 j hj, k.2 j hj]⟩

lemma chip_val (h : l.Till U) (x) :
    (l.chip U h).val x = U.indicator (fun _ => 1) x := rfl

lemma Bank.display (h : l.Bank u) (k : l.Till U) (b : l.Confined u U) :
    u ∈ (Submodule.span ℝ {w | l.Display U w}).topologicalClosure := by
  change u ∈ closure (Submodule.span ℝ {w | l.Display U w} : Set l.Weight)
  refine Metric.mem_closure_iff.mpr (fun ε pos => ?_)
  obtain ⟨_, ⟨_, V, hv, r, rfl⟩, e⟩ := Metric.mem_closure_iff.mp h.dense ε pos
  let w := ∑ i, r i • l.chip (U ∩ V i) (Till.inter k (hv i))
  refine ⟨w, Submodule.sum_mem _ (fun i _ => ?_), lt_of_le_of_lt ?_ e⟩
  · exact Submodule.subset_span ⟨_, Set.inter_subset_left, _, _, rfl⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply Plaques.norm_le (norm_nonneg _)
  intro x
  change ‖u.val x - w.val x‖ ≤ _
  by_cases hx : x ∈ U
  · apply le_trans _ (Plaques.norm_apply_le (u - ∑ i, r i • l.chip _ (hv i)).val x)
    have cut (i) : (l.chip _ (Till.inter k (hv i))).val x =
        (l.chip _ (hv i)).val x := by
      rw [chip_val, chip_val]
      by_cases hy : x ∈ V i <;> simp [hy, hx]
    simp [w, cut]
  · rw [b x hx]
    have : w.val x = 0 := by simp [w, chip_val, hx]
    rw [this, sub_zero, norm_zero]
    exact norm_nonneg _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
