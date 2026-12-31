module
public import OAI.NumberTheory.Langlands.Plaques.Overcast

/-!
# Finite cover transfer

On the upgraded plaque algebra a finite collection of translates of
events covers a cylinder. Transfer this finite constraint to original
plaques of the proper levels, with arbitrarily small out-of-event
charge. First approximate, then repair leftover: one template can pay
for the leftover as its finitely many relevant translates cost little.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Filter Set Topology MulOpposite LatticeModifications

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P Q : Plaques J D}

namespace Cirrus

variable (P) {s t : Set D}

lemma charge_empty : P.μ ∅ = 0 := by
  simpa using (P.add P.alg.empty_mem P.alg.empty_mem (by simp)).symm

lemma charge_mono (hs : s ∈ P.large) (ht : t ∈ P.large) (h : s ⊆ t) :
    P.μ s ≤ P.μ t := by
  have hd := P.alg.sdiff_mem ht hs
  calc
    _ ≤ P.μ s + P.μ (t \ s) := le_add_of_nonneg_right (P.nonneg hd)
    _ = P.μ t := by rw [← P.add hs hd disjoint_sdiff_self_right, union_sdiff_cancel h]

lemma charge_union (hs : s ∈ P.large) (ht : t ∈ P.large) :
    P.μ (s ∪ t) ≤ P.μ s + P.μ t := by
  have hd := P.alg.sdiff_mem ht hs
  rw [← union_sdiff_self, P.add hs hd disjoint_sdiff_self_right]
  exact add_le_add le_rfl (charge_mono P hd ht sdiff_subset)

lemma charge_biUnion {ι : Type*} (u : Finset ι) {f : ι → Set D}
    (hf : ∀ i ∈ u, f i ∈ P.large) :
    P.μ (⋃ i ∈ u, f i) ≤ ∑ i ∈ u, P.μ (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [charge_empty]
  | @insert i u hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (charge_union P hf.1 (P.alg.biUnion_mem _ hf.2)).trans
      (add_le_add le_rfl (ih hf.2))

variable {P}

variable [IsTopologicalGroup J]

/-- Saturate all transports from a compact-open coset. Uniform charge
loss when stabilized by a fixed neighbourhood. -/
lemma sweep (P : Plaques J D) (W : Set J) (hW : W ∈ 𝓝 1)
    (K : Subgroup J) (hK : IsCompact (K : Set J)) (g : J) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ P.large, (∀ j ∈ W, ∀ x, op j • x ∈ s ↔ x ∈ s) →
      ∃ t ∈ P.large, Fixed K t ∧ (∀ x ∈ s, op g • x ∈ t) ∧ P.μ t ≤ c * P.μ s := by
  let r (k : J) := k * g⁻¹
  obtain ⟨u,hu,cov⟩ := hK.elim_nhds_subcover
    (fun k => {j | (r k)⁻¹ * r j ∈ W}) (by
      intro k _
      have h : Continuous (fun j => (r k)⁻¹ * r j) :=
        continuous_const.mul (continuous_id.mul continuous_const)
      exact h.continuousAt.preimage_mem_nhds (by simpa))
  refine ⟨u.card + 1, by positivity, ?_⟩
  intro s hs fixed
  let f (k : J) := (op (r k) • ·) ⁻¹' s
  have hf (k) (_ : k ∈ u) : f k ∈ P.large := P.trans hs _
  let t := ⋃ k ∈ u, f k
  have enters (j : J) (hj : j ∈ K) (x) (hx : op (r j) • x ∈ s) : x ∈ t := by
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp (cov hj)
    apply mem_iUnion₂.mpr
    refine ⟨k,hk,(fixed _ h _).mp ?_⟩
    change _ • op (r k) • x ∈ s
    rwa [← mul_smul, ← op_mul, mul_inv_cancel_left]
  have stable (j : J) (hj : j ∈ K) (x) (hx : op j • x ∈ t) : x ∈ t := by
    obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp hx
    apply enters (j * k) (K.mul_mem hj (hu _ hk))
    rw [show r (j * k) = j * r k from mul_assoc .., op_mul, mul_smul]
    exact h
  refine ⟨t,P.alg.biUnion_mem u hf,?_,?_,(charge_biUnion P u hf).trans ?_⟩
  · intro j hj
    exact Set.ext fun x => ⟨stable j hj x, fun h =>
      stable j⁻¹ (K.inv_mem hj) (op j • x) (by simpa)⟩
  · intro x hx
    apply enters 1 K.one_mem
    simpa [r]
  · simp_rw [f, P.invariant hs]
    simpa [add_mul] using le_add_of_nonneg_right (a := (u.card : ℝ) * P.μ s) (P.nonneg hs)

variable {R L : Type*} (r : L → R) (g : L → J) (q : Finset L)

def requests (B : R → Set D) : Set D := ⋃ l ∈ q, (op (g l) • ·) ⁻¹' (B (r l))

omit [IsTopologicalGroup J] in
lemma requests_large {B : R → Set D} (m : ∀ i, B i ∈ P.large) :
    requests r g q B ∈ P.large :=
  P.alg.biUnion_mem _ (fun _ _ => P.trans (m _) _)

omit [IsTopologicalGroup J] in
lemma requests_cost {B : R → Set D} (m : ∀ i, B i ∈ P.large) {δ : ℝ}
    (h : ∀ i, P.μ (B i) ≤ δ) :
    P.μ (requests r g q B) ≤ q.card * δ :=
  (charge_biUnion P _ (fun _ _ => P.trans (m _) _)).trans
    (by
      simp only [P.invariant (m _)]
      simpa using (Finset.sum_le_sum (s := q) (fun l _ => h (r l))))

omit [TopologicalSpace J] [IsTopologicalGroup J] in
lemma requests_sdiff (B C : R → Set D) :
    requests r g q B \ requests r g q C ⊆ requests r g q (fun i => B i \ C i) := by
  intro x h
  obtain ⟨l,hl,m⟩ := mem_iUnion₂.mp h.1
  exact mem_iUnion₂.mpr ⟨l,hl,m,fun hn => h.2 (mem_iUnion₂.mpr ⟨l,hl,hn⟩)⟩

lemma requests_smooth (A : R → PlaqueRoot Q) :
    ∀ᶠ j in 𝓝 (1 : J), ∀ B : R → Set D, (∀ i, Fixed (A i).K (B i)) →
      ∀ x, op j • x ∈ requests r g q B ↔ x ∈ requests r g q B := by
  have key : ∀ᶠ j in 𝓝 (1 : J), ∀ l ∈ q, (g l)⁻¹ * j * g l ∈ (A (r l)).K := by
    refine (eventually_all_finset q).mpr fun l _ => ?_
    exact (((continuous_const.mul continuous_id).mul continuous_const).tendsto (1 : J)).eventually
      ((A (r l)).openK.mem_nhds (by simp))
  filter_upwards [key] with j hj B fixed x
  simp only [requests, mem_iUnion₂, mem_preimage]
  refine exists_congr fun l => exists_congr fun hl => ?_
  have e := Set.ext_iff.mp (fixed _ _ (hj l hl)) (op (g l) • x)
  simp only [mem_preimage, ← mul_smul, ← op_mul, mul_assoc, mul_inv_cancel_left] at e ⊢
  exact e

lemma patch (h : P.Overcast Q)
    (hs : s ∈ P.large) (A : R → PlaqueRoot Q) (ε : R → ℝ) (he : ∀ i, 0 < ε i)
    (pays : s ⊆ requests r g q (fun i => (A i).S)) :
    ∃ B : R → Set D,
      (∀ i, B i ∈ P.large ∧ Fixed (A i).K (B i) ∧ P.μ (B i \ (A i).S) ≤ ε i) ∧
      s ⊆ requests r g q B := by
  classical
  simp_rw [← h.mass]
  rcases Finset.eq_empty_or_nonempty q with rfl|⟨a,ha⟩
  · refine ⟨fun _ => ∅,fun i => ⟨P.alg.empty_mem,by intro; simp,by simp [charge_empty,(he i).le]⟩,?_⟩
    simpa [requests] using pays
  obtain ⟨W,hW,Wgood⟩ := eventually_iff_exists_mem.mp
    ((P.smooth hs).and (requests_smooth r g q A))
  obtain ⟨c,hc,sweep⟩ := sweep P W hW (A (r a)).K (A (r a)).compactK (g a)
  have size : 0 < (q.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨a,ha⟩
  let δ := (ε (r a) / 2 / c) / q.card
  have d : 0 < δ := by dsimp [δ]; have := he (r a); positivity
  choose B m level acc using
    fun i => h.dense (A i) (min δ (ε i / 2)) (by have := he i; positivity)

  have misses i := Q.alg.sdiff_mem (A i).large (h.large (m i))
  have extra i := Q.alg.sdiff_mem (h.large (m i)) (A i).large
  have extra_small i : Q.μ (B i \ (A i).S) ≤ ε i / 2 :=
    (le_add_of_nonneg_left (Q.nonneg (misses i))).trans ((acc i).le.trans (min_le_right ..))
  let bad := s \ requests r g q B
  have mb := P.alg.sdiff_mem hs (requests_large r g q m)
  have budget : P.μ bad ≤ ε (r a) / 2 / c := by
    rw [← h.mass]
    refine (charge_mono Q (h.large mb) (requests_large r g q misses)
      (fun x hx => requests_sdiff _ _ _ _ _ ⟨pays hx.1,hx.2⟩)).trans ?_
    refine (requests_cost r g q misses (δ := δ) ?_).trans (mul_div_cancel₀ _ size.ne').le
    intro i
    exact (le_add_of_nonneg_right (Q.nonneg (extra i))).trans ((acc i).le.trans (min_le_left ..))
  obtain ⟨t,mt,level_t,pay,cost⟩ := sweep bad mb (by
    intro j hj x
    exact and_congr (Set.ext_iff.mp (Wgood _ hj).1 x) (not_congr ((Wgood _ hj).2 B level x)))

  let C (i) := if i = r a then B i ∪ t else B i
  have sub i : B i ⊆ C i := by unfold C; split; exact subset_union_left; exact subset_rfl
  refine ⟨C,?_,?_⟩
  · intro i
    unfold C
    split
    · next e =>
        subst i
        refine ⟨P.alg.union_mem (m _) mt, ?_, ?_⟩
        · intro j hj
          rw [preimage_union, level _ _ hj, level_t _ hj]
        rw [union_sdiff_distrib]
        have t' := Q.alg.sdiff_mem (h.large mt) (A (r a)).large
        have cut := charge_mono Q t' (h.large mt) sdiff_subset
        refine (charge_union Q (extra _) t').trans ((add_le_add (extra_small _) cut).trans ?_)
        rw [h.mass]
        simpa using add_le_add (le_refl (ε (r a) / 2))
          (cost.trans ((le_div_iff₀' hc).mp budget))
    · exact ⟨m i,level i,(extra_small i).trans (half_le_self (he i).le)⟩
  · intro x hx
    by_cases ok : x ∈ requests r g q B
    · obtain ⟨l,hl,hx⟩ := mem_iUnion₂.mp ok
      exact mem_iUnion₂.mpr ⟨l,hl,sub _ hx⟩
    · exact mem_iUnion₂.mpr ⟨a,ha,by simpa [C] using Or.inr (pay x ⟨hx,ok⟩)⟩

end Cirrus
end OAI.NumberTheory.Langlands.Plaques
