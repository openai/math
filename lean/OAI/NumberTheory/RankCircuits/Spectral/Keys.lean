/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral.Bank

open EC
variable {E : Env} {X : Type} (J : Job E)

/-- Enough flat keys to climb the rod via unary pencil
surjectivity; the last key is available for bulk draws. -/
abbrev Flat (ℓ N : ℕ) := Bool ⊕ (Fin N × Fin (ℓ ^ 2))

def last (ℓ p : ℕ) (s : X → Grid J.d) :=
  (basic J false).read ∘ (((ℓ ^ p : ℕ) : ℤ) • s)

def key (ℓ N p : ℕ) (s : X → Grid J.d) : Flat ℓ N → X → J.K :=
  Sum.elim (fun b => (basic J b).read ∘ s)
    (fun t => last J ℓ (min t.1.val p) s)

def sweep (ℓ N p : ℕ) (s : X → Grid J.d) :=
  ∏ i, cell (J.incl ∘ key J ℓ N p s i)

/-- Coverage through degree `bound`, with margin for relabeling. -/
private def Full (s : X → Grid J.d) (M : Submodule ℂ (X → ℂ)) (bound : ℕ) : Prop :=
  ∃ (d : ℤ) (z : Z), bound + 2 ≤ d ∧
    Below (series E.T d z (fun x => (s x).val.up)) M

variable {J} {s : X → Grid J.d} {M : Submodule ℂ (X → ℂ)}
  {a b p N ℓ : ℕ}

private theorem Full.mono (h : Full J s M b) (le : a ≤ b) :
    Full J s M a := by
  obtain ⟨d,z,g,t⟩ := h
  exact ⟨d,z,by omega,t⟩

private theorem Full.next (h : Full J s M b) (pos : 0 < ℓ) (le : 2 * (ℓ ^ p)^2 ≤ b) :
    Full J s (M * cell (J.incl ∘ last J ℓ p s)) (b + 2 * (ℓ ^ p)^2) := by
  obtain ⟨d,z,g,t⟩ := h
  let c : ℤ := (ℓ ^ p : ℕ)
  have gap : c^2 * 2 < d := by
    rw [mul_comm]
    exact lt_of_le_of_lt (show 2 * c^2 ≤ (b : ℤ) by unfold c; exact_mod_cast le) (by omega)
  let T := basic J false
  let y := fun x => (s x).val.up
  let x := fun i => c • y i
  have read : T.toPencil.Reads x (J.incl ∘ last J ℓ p s) :=
    T.reads (c • s) x fun i => by dsimp [x,y]; rw [map_zsmul,pr_up]
  rw [mul_comm M]
  refine ⟨c^2 * 2 + d, c • T.label + z, ?_, Below.trans (Below.of_le ?_) (read.above.mul t)⟩
  case refine_1 =>
    show _ ≤ c^2 * 2 + d
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,mul_comm (c^2)]
    unfold c
    omega
  intro _ hf
  obtain ⟨f,sec,rfl⟩ := mem_series.mp hf
  obtain ⟨u,v,hu,hv,e⟩ :=
    Theta.pencil_trick (T.den_sec.pull c) (T.num_sec.pull c)
      (fun _ => T.cover _) (by unfold c; positivity) gap.le (by omega) sec
  replace e : (fun i => f (y i)) =
      (T.den ∘ x) * (u ∘ y) + (T.num ∘ x) * (v ∘ y) :=
    funext fun _ => e _
  rw [e]
  exact Submodule.add_mem _
    (Submodule.mul_mem_mul (mem_series_of T.den_sec x) (mem_series_of hu y))
    (Submodule.mul_mem_mul (mem_series_of T.num_sec x) (mem_series_of hv y))

private theorem Full.repeated (h : Full J s M b) (pos : 0 < ℓ)
    (le : 2 * (ℓ ^ p)^2 ≤ b) (k : ℕ) :
    Full J s (M * cell (J.incl ∘ last J ℓ p s) ^ k)
      (b + k * (2 * (ℓ ^ p)^2)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,← mul_assoc,add_mul,one_mul,← add_assoc]
    exact ih.next pos (by omega)

private theorem sweep_eq (ℓ N p) (s : X → Grid J.d) :
    sweep J ℓ N p s =
      (cell (J.incl ∘ (basic J true).read ∘ s) *
       cell (J.incl ∘ (basic J false).read ∘ s)) *
      ∏ i ∈ Finset.range N, cell (J.incl ∘ last J ℓ (min i p) s) ^ (ℓ^2) := by
  rw [sweep,Fintype.prod_sum_type,Fintype.prod_prod_type,
      ← Fin.prod_univ_eq_prod_range]
  simp [key]

private theorem full_sweep (s : X → Grid J.d) (pos : 0 < ℓ) (N p) :
    Full J s (sweep J ℓ N p s) (2 * (ℓ ^ min N p)^2) := by
  induction N with
  | zero =>
    rw [sweep_eq,Finset.range_zero,Finset.prod_empty,mul_one,Nat.zero_min,pow_zero]
    have r (b) := (basic J b).reads s (fun x => (s x).val.up) fun _ => pr_up _
    have h := (r true).pairs (r false) (basic_label_ne J).symm 1
    rw [pow_one] at h
    exact ⟨_,_,by norm_num,h⟩
  | succ N ih =>
    rw [sweep_eq,Finset.prod_range_succ,← mul_assoc,← sweep_eq]
    apply (ih.repeated pos le_rfl _).mono
    by_cases w : p ≤ N
    · rw [min_eq_right (by omega),min_eq_right w]; omega
    rw [min_eq_left (by omega), min_eq_left (by omega),pow_succ]
    exact le_add_of_nonneg_of_le (by omega) (by apply le_of_eq; ring)

/-- climb through `p`, then the last probe repeated. -/
theorem keys_cover [Finite X] (s : X → Grid J.d)
    (pos : 0 < ℓ) (hp : p ≤ N) {d k : ℕ} (le : d ≤ (k+1)*(2 * (ℓ ^ p)^2)) (z) :
    Below (series E.T d z (fun x => (s x).val.up))
      (sweep J ℓ N p s * cell (J.incl ∘ last J ℓ p s) ^ k) := by
  have h := full_sweep s pos N p
  rw [min_eq_right hp] at h
  rw [add_mul,one_mul] at le
  obtain ⟨e,w,g,t⟩ := h.repeated pos le_rfl k
  exact (series_mono (by omega)).trans t

end OAI.NumberTheory.RankCircuits.Spectral.Bank
