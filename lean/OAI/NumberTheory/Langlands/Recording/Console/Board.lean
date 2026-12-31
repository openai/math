module

public import OAI.NumberTheory.Langlands.Recording.Console.Mirror.Gates
public import OAI.NumberTheory.Langlands.Recording.Console.Row

/-! Selecting many controls. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open CategoryTheory.Langlands

open scoped Ac

open Mirror

variable {I : Type} {C : Ac.{0}} [Tensor C]

def panel (A : Room I C) {K : Type} [Fintype K] (a : K → Row A A) (q : K → Col A A) :
    A.End :=
  fun i j => ∑ k, a k i ⊗ₐ q k j

variable [Abel C] [Measured C] [TensorMeasured C] [QLinear C]

def Gain (m : Motion I C) (L δ : ℝ) (K : Type) [Fintype K] (e : ℝ) : Prop :=
  ∀ {A}, Play m L δ A →
    ∀ (a : K → Row A A) (q : K → Col A A),
      (∀ j, Keys fun k => q k j) → m.shear _ (panel A a q) ≤ e

theorem Gain.double {m : Motion I C} {L δ : ℝ} {K : Type} [Fintype K] {e : ℝ}
    (old : Gain m L δ K e) : Gain m L δ (K ⊕ K) (e + 96*δ) := by
  intro A z a q keys
  refine le_of_forall_pos_le_add fun ε pe => ?_
  obtain ⟨b,p,h⟩ := thin_enough pe L
  obtain ⟨n,rfl⟩ : ∃ n, b = n+1 := ⟨b-1, by omega⟩
  let s := Strip.standard A (Fin (n+1))
  let q' (j) (k) := q k j
  let d := panel s.rack
    (fun k i => train (s.data i) (a (.inl k) i) (a (.inr k) i))
    (fun k j => fold (q' j) k)
  have hd : m.shear _ d ≤ e :=
    old (z.rack s) _ _ (fun j => folded _ (keys j))
  let shiftBy σ := shift s.rack (fun i => perm (s.data i) σ) (fun j => ctl (q' j))
  let f := shiftBy col ≫ₛ d ≫ₛ shiftBy row
  have hf : m.shear _ f ≤ e + 96*δ :=
    le_trans ((z.rack s).flip (fun _ => twice _ _ col_twice) (fun _ => twice _ _ row_twice)
      (fun j => ctl_sq _ (keys j)) d) (add_le_add_left hd _)
  rw [← Nat.card_fin (n+1)] at h
  refine le_trans (z.one_row s (Fin.last n) f _ ?_) (add_le_add hf h)
  intro c r l ne
  funext i j
  have g := gates (q' j) (keys j) (s.data i) (fun k => a k i) l (fun e => ne (Fin.ext e))
  split
  · rename_i k
    exact (g.trans (ite_eq_left k))
  · rename_i k
    exact (g.trans (ite_eq_right k))

theorem gain_some (m : Motion I C) (L δ : ℝ) (n : ℕ) :
    ∃ (K : Type) (_ : Fintype K), Fintype.card K = 2^n ∧
      Gain m L δ K ((16 + 96*n) * δ) := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, by simp, ?_⟩
    intro A z a q _
    have : panel A a q = knot A A (a ()) (q ()) := by
      funext i j
      simp [panel,knot]
    rw [this]
    simpa using z.knot_bound (a ()) (q ())
  | succ n ih =>
    obtain ⟨K,t,p,h⟩ := ih
    refine ⟨K ⊕ K, inferInstance, ?_, ?_⟩
    · rw [Fintype.card_sum,p,pow_succ]; ring
    · rw [Nat.cast_succ,
        show (16+96*((n:ℝ)+1))*δ = (16+96*n)*δ + 96*δ by ring]
      exact h.double

theorem gain (m : Motion I C) (L δ : ℝ) {n : ℕ} {J : Type} [Fintype J]
    (h : Fintype.card J ≤ 2^n) : Gain m L δ J ((16 + 96*n) * δ) := by
  obtain ⟨K,t,p,g⟩ := gain_some m L δ n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (h.trans_eq p.symm)
  intro A z a q keys
  let b := Function.extend e a 0
  let r := Function.extend e q 0
  have at_r (k j) : r (e k) j = q k j := congrFun (e.injective.extend_apply ..) j
  have off (k) (hk : k ∉ Set.range e) (j) : r k j = 0 :=
    congrFun (Function.extend_apply' _ _ _ hk) j
  have : panel A a q = panel A b r := by
    funext i j
    apply Fintype.sum_of_injective e e.injective
    · intro k hk
      rw [off k hk,tMap_zero]
    · intro k
      unfold b
      rw [at_r,e.injective.extend_apply]
  rw [this]
  refine g z b r fun j => ⟨fun k => ?_, fun {k l} h => ?_⟩
  · by_cases hk : k ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hk
      rw [at_r]
      exact (keys j).sq k
    · rw [off _ hk,Mor.zero_seq]
  · by_cases hk : k ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hk
      by_cases hl : l ∈ Set.range e
      · obtain ⟨l,rfl⟩ := hl
        rw [at_r,at_r]
        exact (keys j).off (ne_of_apply_ne _ h)
      · rw [off _ hl,Mor.seq_zero]
    · rw [off _ hk,Mor.zero_seq]

end OAI.NumberTheory.Langlands.Recording.Console
