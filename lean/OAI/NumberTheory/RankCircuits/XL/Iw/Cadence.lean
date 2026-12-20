module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Bin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

/-- Fixed by the pⁿ-th powers. -/
def Period (D : ι → End ℤ_[p] H) (n : ℕ) (x : H) : Prop :=
  ∀ i, ((D i + 1) ^ (p.val ^ n)) x = x

lemma Period.next (hx : Period D n x) : Period D (n+1) x := by
  intro i
  rw [pow_succ, pow_mul]
  suffices h : ∀ k : ℕ, (((D i + 1) ^ (p.val ^ n)) ^ k) x = x from h p.val
  intro k
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, End.mul_apply, hx i, ih]

lemma period_iff_kill (hx : p.val • x = 0) :
    Period D n x ↔ ∀ i, (D i ^ (p.val ^ n)) x = 0 := by
  simp_rw [← char_p hx D, sub_eq_zero]
  rfl

lemma Cool.period_of (hx : Cool D d x) (z : p.val • x = 0) (hd : d ≤ p.val ^ n) :
    Period D n x := by
  apply (period_iff_kill z).mpr
  intro i
  exact cool_zero_iff.mp ((hx.iterate i _).mono (by omega))

/-- Bounded torsion, periodic part. -/
def vault (D : ι → End ℤ_[p] H) (m n : ℕ) : Submodule ℤ_[p] H where
  carrier := {x | p.val ^ m • x = 0 ∧ Period D n x}
  zero_mem' := ⟨smul_zero _, fun _ => map_zero _⟩
  add_mem' hx hy := ⟨by rw [smul_add, hx.1, hy.1, add_zero],
    fun i => by rw [map_add, hx.2 i, hy.2 i]⟩
  smul_mem' _ _ hx := ⟨by rw [smul_comm, hx.1, smul_zero],
    fun i => by rw [map_smul, hx.2 i]⟩

lemma mem_vault : x ∈ vault D m n ↔ p.val ^ m • x = 0 ∧ Period D n x := Iff.rfl

lemma mem_vault_one : x ∈ vault D 1 n ↔ p.val • x = 0 ∧ Period D n x := by
  rw [mem_vault, pow_one]

/-- Centrality one-period back. -/
def Cadence (D : ι → End ℤ_[p] H) : Prop :=
  ∀ ⦃n x⦄, Period D (n+1) x → ∀ i j,
    ((D i + 1) ^ (p.val ^ n)) (D j x) = D j (((D i + 1) ^ (p.val ^ n)) x)

lemma Cadence.holds (c : Cadence D) : Holds D (vault D m n) := by
  intro j x hx
  obtain ⟨z, u⟩ := mem_vault.mp hx
  exact ⟨by rw [← map_nsmul, z, map_zero],
    fun i => by rw [c u.next i j, u i]⟩

/-- Abstract descent: peel kernels of nilpotent words successively. -/
lemma nilpotents
    (hm : Holds D M) (ws : List (List (Option ι)))
    (nil : ∀ w ∈ ws, ∃ n : ℕ, ∀ x ∈ M, ((word D w) ^ n) x = 0)
    (cent : ∀ w ∈ ws, ∀ x ∈ M, ∀ i, word D w (D i x) = D i (word D w x))
    (base : ∃ d, ∀ x ∈ M, (∀ w ∈ ws, word D w x = 0) → Cool D d x) :
    ∃ d, ∀ x ∈ M, Cool D d x := by
  induction ws generalizing M with
  | nil =>
    obtain ⟨d, hd⟩ := base
    exact ⟨d, fun x hx => hd x hx (by simp)⟩
  | cons w ws ih =>
    have c := cent w (by simp)
    let K := M ⊓ LinearMap.ker (word D w)
    have hK : Holds D K := by
      rintro i x ⟨hx, hk⟩
      refine ⟨hm i hx, ?_⟩
      change word D w x = 0 at hk
      change word D w (D i x) = 0
      rw [c _ hx i, hk, map_zero]
    obtain ⟨d, hd⟩ := ih hK
      (fun u hu => (nil u (List.mem_cons_of_mem _ hu)).imp fun _ h x hx => h x hx.1)
      (fun u hu x hx => cent u (List.mem_cons_of_mem _ hu) x hx.1)
      (base.imp <| by
        intro _ h x hx hws
        apply h x hx.1
        rw [List.forall_mem_cons]
        exact ⟨hx.2, hws⟩)
    obtain ⟨n, hn⟩ := nil w (by simp)
    refine ⟨d * n, fun x hx => ?_⟩
    have z := hn x hx
    clear hn
    induction n generalizing x with
    | zero =>
      rw [pow_zero, End.one_apply] at z
      rw [z]; exact cool_zero _ _
    | succ n ihn =>
      rw [pow_succ, End.mul_apply] at z
      have hy := ihn (word D w x) (hm.read w hx) z
      rw [Nat.mul_succ, Nat.add_comm, cool_add_iff]
      intro l hl
      apply hd
      refine ⟨hm.read l hx, LinearMap.mem_ker.mpr ?_⟩
      have cc (v) : word D w (word D v x) = word D v (word D w x) := by
        induction v with
        | nil => rfl
        | cons i v iv =>
          rw [word_cons, End.mul_apply, End.mul_apply, ← iv]
          cases i with
          | none => simp [End.natCast_apply]
          | some i => exact c _ (hm.read _ hx) i
      rw [cc, hy l hl]

lemma Cadence.bound_one [Fintype ι] (c : Cadence D) (n : ℕ) :
    ∃ d, ∀ x ∈ vault D 1 n, Cool D d x := by
  induction n with
  | zero =>
    refine ⟨1, fun x hx => ?_⟩
    obtain ⟨z, u⟩ := mem_vault_one.mp hx
    exact cool_one_iff'.mpr ⟨z, by simpa using (period_iff_kill z).mp u⟩
  | succ n ih =>
    let f (i : ι) := List.replicate (p.val ^ n) (some i)
    have fw (i) : word D (f i) = D i ^ (p.val ^ n) := word_replicate D _ (some i)
    refine nilpotents c.holds (Finset.univ.toList.map f) ?_ ?_ ?_
    · intro w hw
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
      refine ⟨p.val, fun x hx => ?_⟩
      obtain ⟨z, u⟩ := mem_vault_one.mp hx
      rw [fw, ← pow_mul, ← pow_succ]
      exact (period_iff_kill z).mp u i
    · intro w hw x hx j
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hw
      have zy := (mem_vault_one.mp (c.holds j hx)).1
      obtain ⟨z, u⟩ := mem_vault_one.mp hx
      rw [fw, ← char_p z D, ← char_p zy D, map_sub, c u i j]
    · obtain ⟨d, hd⟩ := ih
      refine ⟨d, fun x hx hw => hd x ?_⟩
      obtain ⟨z, -⟩ := mem_vault_one.mp hx
      refine mem_vault_one.mpr ⟨z, (period_iff_kill z).mpr (fun i => ?_)⟩
      rw [← fw]
      exact hw _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)

lemma Cadence.bound [Fintype ι] (c : Cadence D) (m n : ℕ) :
    ∃ d, ∀ x ∈ vault D m n, Cool D d x := by
  refine nilpotents c.holds [[none]] ?_ ?_ ?_
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨m, fun x hx => ?_⟩
    rw [word_cons, word_nil, mul_one, ← word_replicate, word_replicate_none_apply]
    exact hx.1
  · intro w hw x _ i
    obtain rfl := List.mem_singleton.mp hw
    simp [End.natCast_apply]
  · obtain ⟨d, hd⟩ := c.bound_one n
    refine ⟨d, fun x hx hw => hd x (mem_vault_one.mpr ⟨?_, hx.2⟩)⟩
    simpa [End.natCast_apply] using hw [none] (by simp)

end OAI.NumberTheory.RankCircuits.XL.Iw
