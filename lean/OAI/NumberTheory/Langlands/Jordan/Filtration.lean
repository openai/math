module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Langlands.Jordan.Defs

/-!
# Monodromy filtration of a nilpotent operator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End

variable (N : End k V)

/-- Deligne monodromy filtration centered at zero, expressing bijectivity
on opposite grades via elementary conditions. -/
structure IsMonodromyFiltration (M : ℤ → Submodule k V) : Prop where
  mono : Monotone M
  low : ∃ j, M j = ⊥
  high : ∃ j, M j = ⊤
  step {j x} : x ∈ M j → N x ∈ M (j-2)
  inj (j : ℕ) {x} : x ∈ M j → (N ^ j) x ∈ M (-j-1) → x ∈ M (j-1)
  surj (j : ℕ) {x} : x ∈ M (-j) → ∃ y ∈ M j, x - (N ^ j) y ∈ M (-j-1)

/-- Explicit formula. -/
def fil (j : ℤ) : Submodule k V :=
  ⨆ m : ℕ, ⨆ i : ℕ, ⨆ _ : (m : ℤ) - 2 * i ≤ j,
    (LinearMap.ker (N ^ (m+1))).map (N ^ i)

variable {N} {j : ℤ} {x : V} {m n i : ℕ}

theorem fil_le_iff {S : Submodule k V} :
    fil N j ≤ S ↔ ∀ m i : ℕ, (m : ℤ) - 2*i ≤ j →
      ∀ x, (N ^ (m+1)) x = 0 → (N ^ i) x ∈ S := by
  simp only [fil, iSup_le_iff, Submodule.map_le_iff_le_comap]
  rfl

theorem mem_fil (he : (m : ℤ) - 2*i ≤ j) (hx : (N ^ (m+1)) x = 0) :
    (N ^ i) x ∈ fil N j :=
  fil_le_iff.mp le_rfl m i he x hx

theorem fil_mono : Monotone (fil N) := fun _ _ h =>
  fil_le_iff.mpr fun _ _ he _ => mem_fil (he.trans h)

theorem pow_mem_fil (hx : x ∈ fil N j) (n : ℕ) :
    (N ^ n) x ∈ fil N (j - 2*n) := by
  suffices fil N j ≤ (fil N (j - 2*n)).comap (N ^ n) from this hx
  refine fil_le_iff.mpr fun m i he x hx => ?_
  rw [Submodule.mem_comap, ← mul_apply, ← pow_add]
  exact mem_fil (by omega) hx

theorem mem_fil_of_pow_eq_zero (he : (n : ℤ) - 1 ≤ j) (hx : (N ^ n) x = 0) :
    x ∈ fil N j := by
  cases n with
  | zero => simp at hx; rw [hx]; exact zero_mem _
  | succ m => simpa using mem_fil (i := 0) (j := j) (by omega) hx

theorem fil_high (hn : N ^ n = 0) (he : (n : ℤ) - 1 ≤ j) : fil N j = ⊤ :=
  top_unique fun x _ => mem_fil_of_pow_eq_zero he (by rw [hn]; rfl)

private theorem higher_zero (hx : (N ^ n) x = 0) (he : n ≤ i) : (N ^ i) x = 0 := by
  rw [← Nat.sub_add_cancel he, pow_add, mul_apply, hx, map_zero]

theorem fil_low (hn : N ^ n = 0) (he : j ≤ -n) : fil N j = ⊥ := by
  refine eq_bot_iff.mpr (fil_le_iff.mpr fun m i hmi x hx => ?_)
  rw [Submodule.mem_bot]
  by_cases hi : n ≤ i
  · exact higher_zero (by rw [hn]; rfl) hi
  · exact higher_zero hx (by omega)

/-- Surjectivity to low steps with controlled increase of filtration. -/
theorem map_fil (he : j ≤ n) : (fil N j).map (N ^ n) = fil N (j - 2*n) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact pow_mem_fil hx n
  refine fil_le_iff.mpr fun m i h x hx => ?_
  by_cases hi : n ≤ i
  · exact ⟨(N ^ (i-n)) x, mem_fil (by omega) hx, by
      rw [← mul_apply, ← pow_add, Nat.add_sub_cancel' hi]⟩
  · rw [higher_zero hx (show m+1 ≤ i by omega)]
    exact zero_mem _

private theorem mem_fil_center (he : j = n ∨ j = n - 1) (h : (N ^ n) x ∈ fil N (j - 2*n)) :
    x ∈ fil N j := by
  rw [← map_fil (by omega)] at h
  obtain ⟨y, hy, hyx⟩ := h
  have hd : x - y ∈ fil N j :=
    mem_fil_of_pow_eq_zero (n := n) (by omega) (by rw [map_sub, hyx, sub_self])
  exact sub_add_cancel x y ▸ add_mem hd hy

theorem pow_mem_fil_iff (he : (n : ℤ) - 1 ≤ j) :
    (N ^ n) x ∈ fil N (j - 2*n) ↔ x ∈ fil N j := by
  refine ⟨fun h => ?_, fun hx => pow_mem_fil hx n⟩
  let d := (j - n + 1).toNat
  have h' := pow_mem_fil h d
  rw [← mul_apply, ← pow_add,
    show j - 2*n - 2*d = j - 2*((d+n : ℕ) : ℤ) by omega] at h'
  exact mem_fil_center (Or.inr (by dsimp [d]; omega)) h'

theorem fil_isMonodromyFiltration (hn : IsNilpotent N) :
    IsMonodromyFiltration N (fil N) := by
  obtain ⟨n, hn⟩ := hn
  exact
    { mono := fil_mono
      low := ⟨_, fil_low hn le_rfl⟩
      high := ⟨_, fil_high hn le_rfl⟩
      step := fun hx => by simpa using pow_mem_fil hx 1
      inj := fun j {_} _ hx => (pow_mem_fil_iff (n := j) le_rfl).mp (by
        rw [show (j : ℤ) - 1 - 2*j = -j-1 by omega]; exact hx)
      surj := fun j {x} hx => by
        rw [show -(j : ℤ) = j - 2*j by omega, ← map_fil le_rfl] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨y, hy, by simp⟩ }

namespace IsMonodromyFiltration

variable {M L : ℤ → Submodule k V} (h : IsMonodromyFiltration N M)
include h

theorem pow_step (hx : x ∈ M j) (n : ℕ) : (N ^ n) x ∈ M (j - 2*n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_apply,
      show j - 2*↑(n+1 : ℕ) = j - 2*n - 2 by omega]
    exact h.step ih

theorem upper_recurrence (n : ℕ) :
    M (n - 1) = M n ⊓ (M (-n-1)).comap (N ^ n) :=
  le_antisymm (fun _ hx => ⟨h.mono (by omega) hx,
    (Submodule.mem_comap).mpr (by
      rw [show -(n : ℤ) - 1 = n - 1 - 2*n by omega]
      exact h.pow_step hx _)⟩)
    (fun _ hx => h.inj _ hx.1 hx.2)

theorem lower_recurrence (n : ℕ) :
    M (-n) = M (-n-1) ⊔ (M n).map (N ^ n) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, hd⟩ := h.surj n hx
    exact Submodule.mem_sup.mpr ⟨_, hd, _, ⟨y, hy, rfl⟩, sub_add_cancel ..⟩
  · refine sup_le (h.mono (by omega)) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [show -(n : ℤ) = n - 2*n by omega]
    exact h.pow_step hx _

private theorem bounds : ∃ b : ℕ, ∀ n : ℕ, b ≤ n → M n = ⊤ ∧ M (-n-1) = ⊥ := by
  obtain ⟨i, hi⟩ := h.low
  obtain ⟨j, hj⟩ := h.high
  exact ⟨(-i).toNat + j.toNat, fun n hn =>
    ⟨top_unique (hj ▸ h.mono (show j ≤ n by omega)),
     bot_unique (hi ▸ h.mono (show -(n : ℤ) - 1 ≤ i by omega))⟩⟩

theorem unique (kL : IsMonodromyFiltration N L) : M = L := by
  obtain ⟨a, ha⟩ := h.bounds
  obtain ⟨b, hb⟩ := kL.bounds
  have e (n : ℕ) : M n = L n ∧ M (-n-1) = L (-n-1) := by
    let d := n + a + b
    have hd : M d = L d ∧ M (-d-1) = L (-d-1) :=
      (ha d (by dsimp [d]; omega)).imp
        (fun h => h.trans (hb d (by dsimp [d]; omega)).1.symm)
        (fun h => h.trans (hb d (by dsimp [d]; omega)).2.symm)
    suffices ∀ i ≤ d, M (i : ℕ) = L i ∧ M (-i-1) = L (-i-1) from this n (by dsimp [d]; omega)
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact hd
    | of_succ i _ ih =>
      constructor
      · rw [show (i : ℤ) = ↑(i+1 : ℕ) - 1 by omega, h.upper_recurrence, kL.upper_recurrence,
          ih.1, ih.2]
      · rw [show -(i : ℤ) - 1 = -↑(i+1 : ℕ) by omega, h.lower_recurrence, kL.lower_recurrence,
          ih.1, ih.2]
  funext j
  cases j with
  | ofNat i => exact (e i).1
  | negSucc i =>
    rw [show Int.negSucc i = -i-1 by omega]
    exact (e i).2

theorem nilpotent : IsNilpotent N := by
  obtain ⟨b, hb⟩ := h.bounds
  obtain ⟨hi, hl⟩ := hb b le_rfl
  refine ⟨b+1, LinearMap.ext fun x => ?_⟩
  have hm := h.pow_step (show x ∈ M b by rw [hi]; trivial) (b+1)
  have hm' : _ ∈ M (-b-1) := h.mono (by omega) hm
  rw [hl, Submodule.mem_bot] at hm'
  exact hm'

theorem eq_fil : M = fil N :=
  h.unique (fil_isMonodromyFiltration h.nilpotent)

end IsMonodromyFiltration


variable {U : Type*} [AddCommGroup U] [Module k U] {N' : End k U}

theorem map_mem_fil (f : V →ₗ[k] U) (hf : Function.Semiconj f N N') (hx : x ∈ fil N j) :
    f x ∈ fil N' j := by
  have hp (n : ℕ) : Function.Semiconj f (N ^ n : End k V) (N' ^ n : End k U) := by
    induction n with
    | zero => intro v; simp
    | succ n ih => intro v; rw [pow_succ, pow_succ, mul_apply, mul_apply, ih, hf]
  suffices fil N j ≤ (fil N' j).comap f from this hx
  refine fil_le_iff.mpr fun m i h y hy => ?_
  rw [Submodule.mem_comap, hp]
  exact mem_fil h (by rw [← hp, hy, map_zero])

theorem fil_equiv (e : V ≃ₗ[k] U) (he : Function.Semiconj e N N') :
    e x ∈ fil N' j ↔ x ∈ fil N j := by
  refine ⟨fun hx => ?_, map_mem_fil e.toLinearMap he⟩
  rw [← e.symm_apply_apply x]
  exact map_mem_fil e.symm.toLinearMap (fun y => e.injective (by
    simp only [LinearEquiv.coe_coe, he _, LinearEquiv.apply_symm_apply])) hx

private theorem fil_smul_le {a : k} (ha : a ≠ 0) : fil (a • N) j ≤ fil N j := by
  refine fil_le_iff.mpr fun m i h x hx => ?_
  rw [smul_pow, LinearMap.smul_apply] at hx ⊢
  exact Submodule.smul_mem _ _ (mem_fil h ((smul_eq_zero_iff_right (pow_ne_zero _ ha)).mp hx))

theorem fil_smul {a : k} (ha : a ≠ 0) : fil (a • N) = fil N := by
  funext n
  refine le_antisymm (fil_smul_le ha) ?_
  have h := fil_smul_le (N := a • N) (j := n) (inv_ne_zero ha)
  rwa [inv_smul_smul₀ ha] at h


section Dimension

variable [FiniteDimensional k V]

theorem finrank_step (n : ℕ) (h : j = n ∨ j = n - 1) :
    finrank k (fil N j) =
      finrank k (fil N (j - 2*n)) + finrank k (LinearMap.ker (N ^ n)) := by
  have hl : LinearMap.ker (N ^ n) ≤ fil N j :=
    fun _ hx => mem_fil_of_pow_eq_zero (n := n) (by omega) hx
  have hd := ((N ^ n).domRestrict (fil N j)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, map_fil (by omega), LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hl).finrank_eq] at hd
  exact hd.symm

theorem finrank_symm (hn : IsNilpotent N) (j : ℤ) :
    finrank k (fil N j) + finrank k (fil N (-j-1)) = finrank k V := by
  obtain ⟨b, hb⟩ := hn
  have e (n : ℕ) : finrank k (fil N n) + finrank k (fil N (-n-1)) = finrank k V := by
    suffices ∀ i ≤ n+b, finrank k (fil N (i:ℕ)) + finrank k (fil N (-i-1)) = finrank k V from
      this n (by omega)
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => rw [fil_high hb (by omega), fil_low hb (by omega)]; simp
    | of_succ i _ ih =>
      rw [finrank_step (i+1) (Or.inl rfl),
        show ((i+1:ℕ):ℤ) - 2*(i+1:ℕ) = -i-1 by omega] at ih
      rw [finrank_step (i+1) (j := i) (Or.inr (by omega)),
        show (i:ℤ) - 2*(i+1:ℕ) = -(i+1:ℕ)-1 by omega]
      omega
  cases j with
  | ofNat i => exact e i
  | negSucc i =>
    rw [show Int.negSucc i = -i-1 by omega, show -(-(i:ℤ)-1)-1 = i by omega, add_comm]
    exact e i

end Dimension


section Dual

private theorem dual_pow_apply (N : End k V) (n : ℕ) (φ : Dual k V) (v : V) :
    ((N.dualMap : End k (Dual k V)) ^ n) φ v = φ ((N ^ n) v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_apply, mul_apply]
    exact ih _

theorem nilpotent_dual (hn : IsNilpotent N) :
    IsNilpotent (N.dualMap : End k (Dual k V)) := by
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, ?_⟩
  ext φ v
  rw [dual_pow_apply, hn]
  simp

theorem fil_dual_le :
    fil N.dualMap j ≤ (fil N (-j-1)).dualAnnihilator := by
  refine fil_le_iff.mpr fun m i h φ hφ => (Submodule.mem_dualAnnihilator _).mpr ?_
  intro x hx
  have hi : (N ^ i) x ∈ (fil N (m+1)).map (N ^ (m+1)) := by
    rw [map_fil (by omega)]
    exact fil_mono (by omega) (pow_mem_fil hx i)
  obtain ⟨y, _, hy⟩ := hi
  rw [dual_pow_apply, ← hy, ← dual_pow_apply, hφ]
  rfl

theorem fil_dual [FiniteDimensional k V] (hn : IsNilpotent N) (j : ℤ) :
    fil N.dualMap j = (fil N (-j-1)).dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_le fil_dual_le
  have h := finrank_symm hn j
  have hd := finrank_symm (nilpotent_dual hn) j
  rw [Subspace.dual_finrank_eq] at hd
  have hl := Submodule.finrank_mono (fil_dual_le (N := N) (j := -j-1))
  rw [show -(-j-1)-1=j by omega] at hl
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq (fil N j)
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq (fil N (-j-1))
  omega

end Dual


/-- Every Jordan chain lies in the appropriate filtration degrees. -/
theorem chain_mem_fil (c : Fin (m+1) → V)
    (step : ∀ i : Fin m, N (c i.castSucc) = c i.succ) (last : N (c (Fin.last m)) = 0)
    (i : Fin (m+1)) :
    c i ∈ fil N (m - 2 * i.val) := by
  have e (p : Fin (m+1)) : (N ^ p.val) (c 0) = c p := by
    induction p using Fin.induction with
    | zero => simp
    | succ p ih =>
      rw [Fin.val_succ, pow_succ', mul_apply]
      rw [Fin.val_castSucc] at ih
      rw [ih, step]
  have hm := e (Fin.last m)
  rw [Fin.val_last] at hm
  rw [← e i]
  exact mem_fil le_rfl (by rw [pow_succ', mul_apply, hm, last])

namespace JordanBasis

variable {ι : Type*} {d : ι → ℕ} (B : JordanBasis N 0 d)
  (p : ι)

theorem basis_mem_fil (i : Fin (d p + 1)) :
    B.basis ⟨p, i⟩ ∈ fil N (d p - 2*i.val) :=
  chain_mem_fil (fun j => B.basis ⟨p, j⟩)
    (fun j => by simpa using B.step p j) (by simpa using B.last p) i

private theorem dual_step (i : Fin (d p)) :
    N.dualMap (B.basis.coord ⟨p, i.succ⟩) = B.basis.coord ⟨p, i.castSucc⟩ := by
  classical
  apply B.basis.ext
  rintro ⟨q, j⟩
  change B.basis.coord _ (N _) = _
  by_cases h : q = p
  · subst q
    cases j using Fin.lastCases with
    | last => simp [B.last]
    | cast _ => simp [B.step, Finsupp.single_apply]
  cases j using Fin.lastCases <;> simp [B.last, B.step, h]

private theorem dual_zero :
    N.dualMap (B.basis.coord ⟨p, 0⟩) = 0 := by
  classical
  apply B.basis.ext
  rintro ⟨q, j⟩
  change B.basis.coord _ (N _) = 0
  cases j using Fin.lastCases with
  | last => simp [B.last]
  | cast i =>
    by_cases h : q = p
    · subst q; simp [B.step]
    simp [B.step, h]

theorem coord_mem_fil (i : Fin (d p + 1)) :
    B.basis.coord ⟨p, i⟩ ∈ fil N.dualMap (2*i.val - (d p : ℤ)) := by
  have h := chain_mem_fil (N := N.dualMap) (m := d p)
    (fun j => B.basis.coord ⟨p, j.rev⟩)
    (fun j => by simpa [Fin.rev_castSucc, Fin.rev_succ] using dual_step B p j.rev)
    (by simpa using dual_zero B p) i.rev
  rwa [Fin.rev_rev, show (d p : ℤ) - 2*i.rev.val = 2*i.val - (d p : ℤ)
    by rw [Fin.val_rev]; omega] at h

theorem coord_zero (hx : x ∈ fil N j) (i : Fin (d p+1)) (hi : j < d p - 2*i.val) :
    (B.basis.repr x) ⟨p, i⟩ = 0 := by
  have h := (Submodule.mem_dualAnnihilator _).mp (fil_dual_le (B.coord_mem_fil p i))
  exact h x (fil_mono (by omega) hx)

theorem fil_eq_span (j : ℤ) :
    fil N j = Submodule.span k (B.basis '' {a | (d a.1 : ℤ) - 2*a.2.val ≤ j}) := by
  apply le_antisymm
  · intro x hx
    rw [← B.basis.linearCombination_repr x, Finsupp.linearCombination_apply]
    apply Submodule.sum_mem
    rintro ⟨p,i⟩ hi
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨p,i⟩,
      le_of_not_gt fun h => Finsupp.mem_support_iff.mp hi (B.coord_zero p hx i h),
      rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p,i⟩, hi, rfl⟩
    exact fil_mono hi (B.basis_mem_fil p i)

end JordanBasis

end OAI.NumberTheory.Langlands.Jordan
