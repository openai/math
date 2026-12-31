module
public import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Resolves.Resolution

/-!
# Separate images at a refinement

If p is refined by q, the images of send(q,i) for p-parts i
are independent. Thus rank of the refinement map (p→q) is
the sum of their ranks.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V X Y : C}

theorem rk_sup_orthogonal {ι : Type*} (s : Finset ι) (f : ι → Mor V X)
    (h : ∀ i ∈ s, ∃ p : Mor X X, f i ≫ₐ p = f i ∧
      ∀ j ∈ s, j ≠ i → f j ≫ₐ p = 0) :
    rk (s.sup fun i => (f i).range) = ∑ i ∈ s, (len C).rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Sb.rk_bot]
  | @insert i s hi ih =>
    have hs := ih fun j hj => (h j (Finset.mem_insert_of_mem hj)).imp fun p hp =>
      ⟨hp.1,fun k hk => hp.2 k (Finset.mem_insert_of_mem hk)⟩
    obtain ⟨p,hp,hp'⟩ := h i (Finset.mem_insert_self ..)
    let U := s.sup fun j => (f j).range
    have hu : U ≤ p.ker := Finset.sup_le fun j hj =>
      Mor.range_le_ker_iff.mpr (hp' j (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj)))
    have hd : (f i).range ⊓ U = ⊥ := by
      refine bot_unique ?_
      rintro _ ⟨⟨x,rfl⟩,hx⟩
      have := hu hx
      rwa [Mor.mem_ker, ← Mor.seq_apply, hp] at this
    have hmod := rk_sup_add_rk_inf (f i).range U
    rw [hd, Sb.rk_bot, add_zero, hs] at hmod
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact hmod

variable {M : Type*} [GeneralizedBooleanAlgebra M] {Ω : M} {K : M → Sb V}
  {p q : Finpartition Ω}

namespace Stage

theorem rk_eq (f : Mor (Stage K p) X)
    (h : ∀ i ∈ p.parts, ∃ P : Mor X X, (send K p i ≫ₐ f) ≫ₐ P = send K p i ≫ₐ f ∧
      ∀ j ∈ p.parts, j ≠ i → (send K p j ≫ₐ f) ≫ₐ P = 0) :
    (len C).rk f = ∑ i ∈ p.parts, (len C).rk (send K p i ≫ₐ f) := by
  rw [← rk_sup_orthogonal p.parts (fun i => send K p i ≫ₐ f) h]
  have : f.range = p.parts.sup (fun i => (send K p i ≫ₐ f).range) :=
    le_antisymm (Stage.range_le fun i hi => Finset.le_sup (f := fun i => (send K p i ≫ₐ f).range) hi)
      (Finset.sup_le fun _ _ => Mor.range_seq_le ..)
  rw [Length.rk, this, Sb.rk_eq]

theorem rk_refine (h : Antitone K) (hqp : q ≤ p) :
    (len C).rk (refineMap h hqp) = ∑ i ∈ p.parts, (len C).rk (send K q i) := by
  classical
  rw [rk_eq]
  · exact Finset.sum_congr rfl fun i hi => by rw [send_refine h hqp (Mask.decides_part hi)]
  intro i hi
  refine ⟨bipro.lift (fun k => if (k:M) ≤ i then bipro.proj _ k else 0), ?_, ?_⟩
  · refine bipro.ext_in fun k => ?_
    rw [send_refine h hqp (Mask.decides_part hi), Mor.seq_assoc, bipro.lift_proj]
    split <;> simp_all [send_proj]
  · intro j hj hne
    refine bipro.ext_in fun k => ?_
    rw [send_refine h hqp (Mask.decides_part hj), Mor.seq_assoc, bipro.lift_proj, Mor.zero_seq]
    split
    · rename_i hki
      rw [send_proj, ite_eq_right]
      intro hkj
      exact q.ne_bot k.prop (le_bot_iff.mp (p.disjoint hj hi hne hkj hki))
    · simp

end Stage

omit [Measured C] in
theorem Resolves.le {D : M → Sb V} (h : Resolves D) (S : Sb V)
    (p : Finpartition Ω) {a : M} (ha : Mask.Decides p a)
    (hp : ∀ i ∈ p.parts, i ≤ a → S ≤ D i) :
    S ≤ D (Ω ⊓ a) := by
  classical
  have aux (s : Finset M) (hs : s ⊆ p.parts) : S ≤ D (s.sup id ⊓ a) := by
    induction s using Finset.induction_on with
    | empty => simp [h.bot]
    | @insert i s _ ih =>
      obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sup_insert, id_eq, inf_sup_right, h.sup]
      refine le_inf ?_ (ih hs)
      rcases ha i hi with hi' | hi'
      · rw [inf_eq_left.mpr hi']; exact hp i hi hi'
      · rw [hi'.eq_bot, h.bot]; exact le_top
  simpa [p.sup_parts] using aux p.parts (Finset.Subset.refl _)

omit [Measured C] in
theorem Resolves.ker_send {D : M → Sb X} (h : Resolves D)
    {f : Mor X V} (hf : ∀ i, f.pull (K i) ≤ D i)
    {a : M} (ha : Mask.Decides p a) :
    (f ≫ₐ Stage.send K p a).ker ≤ D (Ω ⊓ a) := by
  classical
  refine h.le _ p ha (fun i hi hia => le_trans ?_ (hf i))
  have hki := (f ≫ₐ Stage.send K p a).ker_le_seq (bipro.proj _ ⟨i,hi⟩)
  rw [Mor.seq_assoc, Stage.send_proj, ite_eq_left hia, Mor.ker_seq f (K i).proj,
    Sb.ker_proj] at hki
  exact hki

open Filter Topology

/-- Kernel of each contribution is detected by every shadow. -/
theorem Assembly.ker_le [LengthComplete C] {b : M → Mor V Y} {μ : M → ℝ}
    (h : Assembly Ω K μ b) {D : M → Sb X} (hD : Resolves D)
    {f : Mor X V} (hf : ∀ i, f.pull (K i) ≤ D i) (a : M) :
    (f ≫ₐ b a).ker ≤ D (Ω ⊓ a) := by
  let S := (f ≫ₐ b a).ker
  suffices gap S (D (Ω ⊓ a)) ≤ μ Ω - μ Ω by
    simpa [S] using this
  refine ge_of_tendsto (h.tendsto_stage_len.sub h.tendsto_leg_rk) ?_
  filter_upwards [Mask.eventually_decides Ω a] with p hp
  refine (gap_anti_right (hD.ker_send hf hp) S).trans ?_
  have : S = (f ≫ₐ Stage.send K p a).pull (h.leg p).ker := by
    rw [← Mor.ker_seq, Mor.seq_assoc, h.send_leg hp]
  rw [this, ← Mor.pull_bot (f ≫ₐ Stage.send K p a)]
  refine (Mor.gap_pull ..).trans ?_
  rw [gap, inf_bot_eq, Sb.rk_bot, sub_zero, Sb.rk_eq]
  exact le_sub_iff_add_le.mpr (Length.ker_add_rk ..).le

end OAI.NumberTheory.Langlands.LatticeModifications
