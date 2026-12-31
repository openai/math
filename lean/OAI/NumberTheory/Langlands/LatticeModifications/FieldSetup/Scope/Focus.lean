module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bank

/-!
# Denseness on wallet weights confined to arbitrary sets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {U V : Set (AutoSpace S.n F)}

lemma Till.union (h : l.Till U) (k : l.Till V) : l.Till (U ∪ V) := by
  let := l.action
  exact ⟨h.1.union k.1, fun j hj => by rw [Set.preimage_union,h.2 j hj,k.2 j hj]⟩

lemma Till.sdiff (h : l.Till U) (k : l.Till V) : l.Till (U \ V) := by
  let := l.action
  exact Gold.Duty.mat_diff h k

variable [HaveLocale] {u v : l.Weight}

/-- Test a finite invoice at each label; if the test rejects zero, its
passed set is a single payable region. -/
lemma Mint.test (h : l.Mint v) {P : ℂ → Prop} (no : ¬ P 0) :
    l.Till {x | P (v.val x)} := by
  classical
  obtain ⟨n,m,a,c,rfl⟩ := h
  let f i := c i • l.chip (m i) (a i)
  suffices ∀ s : Finset (Fin n), l.Till {x | P ((∑ i ∈ s, f i).val x)} from this _
  intro s
  induction s using Finset.induction_on generalizing P with
  | empty =>
    have e : {x | P ((∑ i ∈ (∅ : Finset (Fin n)), f i).val x)} = ∅ := by
      ext x; simpa using no
    rw [e]
    let := l.action
    exact ⟨.empty,fun _ _ => rfl⟩

  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    let g := ∑ j ∈ s, f j
    have e :
        {x | P ((f i + g).val x)} =
        ({x | P (g.val x)} \ m i) ∪ (m i ∩ {x | P (c i + g.val x)}) := by
      ext x
      by_cases hx : x ∈ m i <;> simp [f, chip_val, hx]
    rw [e]
    refine Till.union (Till.sdiff (ih no) (a i)) ?_
    by_cases hp : P (c i + 0)
    · have t := Till.sdiff (a i) (ih (P := fun z => ¬ P (c i + z)) (not_not.mpr hp))
      have eq : m i \ {x | ¬ P (c i + g.val x)} = m i ∩ {x | P (c i + g.val x)} := by
        ext; simp
      exact eq ▸ t
    · exact Till.inter (a i) (ih (P := fun z => P (c i + z)) hp)

lemma Bank.exhibit (h : l.Bank u) (b : l.Confined u U) :
    u ∈ (Submodule.span ℝ {w | l.Display U w}).topologicalClosure := by
  classical
  change u ∈ closure (Submodule.span ℝ {w | l.Display U w} : Set l.Weight)
  refine Metric.mem_closure_iff.mpr (fun ε pos => ?_)
  obtain ⟨v,hv,e⟩ := Metric.mem_closure_iff.mp h.dense (ε/4) (by positivity)
  let V := {x | ε/4 < ‖v.val x‖}
  have t : l.Till V := Mint.test hv (P := fun z => ε/4 < ‖z‖) (by rw [norm_zero]; linarith)
  have ev x : ‖u.val x - v.val x‖ < ε/4 :=
    lt_of_le_of_lt (Plaques.norm_apply_le (u-v).val x)
      (by rw [dist_eq_norm] at e; exact e)
  have sub : V ⊆ U := by
    intro x hx
    by_contra hn
    have en := ev x
    rw [b x hn,zero_sub,norm_neg] at en
    exact lt_asymm en hx
  suffices ∃ w ∈ Submodule.span ℝ {w | l.Display U w},
      ∀ x, w.val x = if x ∈ V then v.val x else 0 by
    obtain ⟨w,hw,f⟩ := this
    refine ⟨w,hw,lt_of_le_of_lt (b := ε/2) ?_ (by linarith)⟩
    rw [dist_eq_norm]
    apply Plaques.norm_le (by positivity)
    intro x
    change ‖u.val x - w.val x‖ ≤ _
    rw [f]
    split_ifs with hx
    · linarith [ev x]
    · have : ‖v.val x‖ ≤ ε/4 := not_lt.mp hx
      rw [sub_zero]
      linarith [ev x, norm_sub_norm_le (u.val x) (v.val x)]
  obtain ⟨_,m,a,c,eq⟩ := hv
  refine ⟨∑ i, c i • l.chip (V ∩ m i) (Till.inter t (a i)), ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun i _ =>
      Submodule.subset_span ⟨_, Set.inter_subset_left.trans sub, _, _, rfl⟩)
  · intro x
    split_ifs with hx
    · rw [eq]
      simp [chip_val, hx, Set.indicator]
    · simp [chip_val, hx, Set.indicator]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
