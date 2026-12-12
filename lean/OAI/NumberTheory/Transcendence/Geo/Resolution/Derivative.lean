module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Filtration

/-!
# Derivative ideals

Build derivative ideals relative to a clean space, for the coefficient
step of resolution. They detect order; also a division lemma along
a hypersurface of contact.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C I J : Ideal P.A} {a b : P.A}
  {n m : ℕ} {δ : P.Diff}

def D (H I : Ideal P.A) : Ideal P.A :=
  I ⊔ Ideal.span {b | ∃ δ : P.Diff, Logs δ H ∧ ∃ a ∈ I, δ a = b}

def jets (H : Ideal P.A) (n : ℕ) : Ideal P.A → Ideal P.A :=
  (D H)^[n]

lemma le_D : I ≤ D H I := le_sup_left

lemma Logs.mem_D (hl : Logs δ H) (ha : a ∈ I) : δ a ∈ D H I :=
  Submodule.mem_sup_right (Ideal.subset_span ⟨δ, hl, a, ha, rfl⟩)

lemma D_le (h : I ≤ J)
    (hd : ∀ δ : P.Diff, Logs δ H → ∀ a ∈ I, δ a ∈ J) :
    D H I ≤ J :=
  sup_le h (Ideal.span_le.mpr (by rintro _ ⟨δ, hl, a, ha, rfl⟩; exact hd δ hl a ha))

lemma D_mono (h : I ≤ J) : D H I ≤ D H J :=
  D_le (h.trans le_D) fun _ hl _ ha => hl.mem_D (h ha)

lemma D_le_fil (hi : I ≤ fil H C (n+1)) : D H I ≤ fil H C n :=
  D_le (hi.trans (fil_anti (Nat.le_succ _))) fun _ hl _ ha => hl.fil (hi ha)


lemma Grade.derivative (g : Grade H C (n+1) I) (h : Flag H C) :
    Grade H C n (D H I) := by
  obtain ⟨a, ha, hs⟩ := g.exists_sharp
  obtain ⟨δ, hl, hd⟩ := h.detect hs
  exact hd.grade (D_le_fil g.le) (hl.mem_D ha)

lemma Flag.D_le_iff (h : Flag H C) (hn : 0 < n) :
    D H I ≤ fil H C n ↔ I ≤ fil H C (n+1) := by
  refine ⟨fun hi => ?_, D_le_fil⟩
  by_contra hi'
  obtain ⟨m, hm, g⟩ := exists_grade_of_not_le hi'
  cases m with
  | zero =>
    have := g.le_fil_iff.mp (le_D.trans hi)
    omega
  | succ m =>
    have := (g.derivative h).le_fil_iff.mp hi
    omega

lemma jets_zero : jets H 0 I = I := rfl
lemma jets_succ : jets H (n+1) I = D H (jets H n I) :=
  Function.iterate_succ_apply' ..

lemma jets_add : jets H (n+m) I = jets H n (jets H m I) :=
  Function.iterate_add_apply ..

lemma le_jets : I ≤ jets H n I := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [jets_succ]; exact ih.trans le_D

lemma jets_step (hn : n ≤ m) : jets H n I ≤ jets H m I := by
  rw [← Nat.sub_add_cancel hn, jets_add]
  exact le_jets

lemma jets_mono (hi : I ≤ J) : jets H n I ≤ jets H n J :=
  (show Monotone (D H) from fun _ _ => D_mono).iterate n hi

lemma jets_le_fil (hi : I ≤ fil H C m) (n : ℕ) :
    jets H n I ≤ fil H C (m-n) := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rcases lt_or_ge n m with hn|hn
    · rw [jets_succ]
      apply D_le_fil
      rwa [show m-(n+1)+1 = m-n by omega]
    · rw [Nat.sub_eq_zero_of_le (hn.trans (Nat.le_succ _)), fil_zero]
      exact le_top

lemma Flag.jets_le_iff (h : Flag H C) (hm : 0 < m) :
    jets H n I ≤ fil H C m ↔ I ≤ fil H C (m+n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [jets_succ, h.D_le_iff hm, ih (Nat.succ_pos _), Nat.add_right_comm m 1 n]
    rfl

lemma Flag.detect_order (h : Flag H C) :
    I ≤ fil H C (n+1) ↔ jets H n I ≤ C := by
  rw [Nat.add_comm, ← h.jets_le_iff Nat.one_pos, h.fil_one]

lemma Flag.detect_order' (h : Flag H C) (hn : 0 < n) :
    I ≤ fil H C n ↔ jets H (n-1) I ≤ C := by
  cases n with
  | zero => omega
  | succ n => exact h.detect_order

lemma Neat.jets_maximal (h : Neat H) (ne : H ≠ ⊤) :
    jets H n I = ⊤ ↔ ¬ I ≤ fil H P.m (n+1) := by
  rw [(h.flag_m ne).detect_order, le_m_iff, not_ne_iff]

lemma Clean.exists_contact {c : ℕ} (h : Clean H c) (hn : 0 < n)
    (hi : ¬ I ≤ fil H P.m (n+1)) :
    ∃ t ∈ jets H (n-1) I, Clean (H ⊔ van t) (c+1) := by
  have ne : H ≠ ⊤ := fun e => hi (by rw [e, fil_top_left]; exact le_top)
  by_contra! bad
  apply hi
  rw [show n+1 = 2 + (n-1) by omega, ← (h.neat.flag_m ne).jets_le_iff (by decide)]
  intro t ht
  by_contra hh
  exact bad t ht ((h.section_iff ne).mpr hh)

lemma Logs.mem_D_of_pow (hl : Logs δ H) (u : IsUnit (δ a))
    (ha : a ^ (n+1) ∈ I) : a ^ n ∈ D H I := by
  have := hl.mem_D ha
  rwa [δ.pow_step, mul_comm _ (δ a), Ideal.unit_mul_mem_iff_mem _ u,
    Ideal.unit_mul_mem_iff_mem _ (P.isUnit_cast (Nat.succ_ne_zero _))] at this

lemma Logs.mem_jets_of_pow (hl : Logs δ H) (u : IsUnit (δ a))
    (ha : a ^ n ∈ I) : a ∈ jets H (n-1) I := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero] at ha
    exact le_jets (by rw [I.eq_top_iff_one.mpr ha]; trivial)
  | succ n ih =>
    cases n with
    | zero => rw [pow_one] at ha; exact ha
    | succ n =>
      change a ∈ jets H n (D H I)
      exact ih (hl.mem_D_of_pow u ha)

lemma Clean.mem_jets_of_pow {c : ℕ} (h : Clean H c)
    (hs : Clean (H ⊔ van a) (c+1)) (hi : H ≤ I)
    (ha : a ^ n ∈ I) : a ∈ jets H (n-1) I := by
  by_cases it : I = ⊤
  · exact le_jets (by rw [it]; trivial)
  have ane : van a ≠ ⊤ := fun e =>
    (le_m it ha) ((van_eq_top.mp e).pow n)
  obtain ⟨δ, hl, hd⟩ := h.diff_section hs (sup_proper (proper_of_le hi it) ane)
  exact hl.mem_jets_of_pow (by rw [hd]; exact isUnit_one) ha

/-! ## Division lemma -/

/-- Testing an order threshold, using restriction and one derivative
in a direction normal to the section. -/
lemma mem_fil_of_section (hl : Logs δ H) {t : P.A} (u : IsUnit (δ t)) (ht : t ∈ C)
    (sec : a ∈ fil (H ⊔ van t) C (n+1))
    (hd : δ a ∈ fil H C n) :
    a ∈ fil H C (n+1) := by
  have ht1 : t ∈ fil H C 1 := pow_le_fil (by simpa)
  let K := fil H C (n+1)
  suffices hh : ∀ r : ℕ, a ∈ K ⊔ van (t ^ (r+1)) by
    have hle : K ⊔ van (t ^ (n+1)) ≤ K :=
      sup_le le_rfl (van_le.mpr (pow_le_fil (Ideal.pow_mem_pow ht _)))
    exact hle (hh n)
  intro r
  induction r with
  | zero =>
    simpa only [zero_add, pow_one, K, fil, sup_right_comm H (van t)] using sec
  | succ r ih =>
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp ih
    obtain ⟨z,rfl⟩ := mem_van_iff.mp hy
    rw [← e, map_add, Ideal.add_mem_iff_right _ (hl.fil hx)] at hd
    rw [← e]
    apply Ideal.add_mem _ (Submodule.mem_sup_left hx)
    -- Euler identity modulo a higher power of t.
    apply (Ideal.unit_mul_mem_iff_mem _ ((P.isUnit_cast (Nat.succ_ne_zero r)).mul u)).mp
    have eq : (((r+1 : ℕ) : P.A) * δ t) * (t^(r+1) * z) =
        δ (t^(r+1) * z) * t - t^(r+1+1) * δ z := by
      rw [δ.mul, δ.pow_step]
      ring
    rw [eq]
    exact Ideal.sub_mem _
      (Submodule.mem_sup_left (mul_mem_fil hd ht1))
      (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (mem_van _)))

lemma test_sequence_of_section (hl : Logs δ H) {t : P.A} (u : IsUnit (δ t)) (ht : t ∈ C)
    (K : ℕ → Ideal P.A)
    (hd : ∀ i : ℕ, i+1 < m → ∀ a ∈ K i, δ a ∈ K i ⊔ K (i+1))
    (sec : ∀ i, i < m → K i ≤ fil (H ⊔ van t) C (m-i)) :
    K 0 ≤ fil H C m := by
  suffices ∀ n i, i+n ≤ m → K i ≤ fil H C n by
    exact this _ _ (by omega)
  intro n
  induction n with
  | zero => intro i _; rw [fil_zero]; exact le_top
  | succ n ih =>
    intro i hi a ha
    apply mem_fil_of_section hl u ht (fil_mem_weaken (by omega) (sec i (by omega) ha))
    by_cases hn : n = 0
    · rw [hn, fil_zero]; trivial
    exact sup_le (ih i (by omega)) (ih (i+1) (by omega)) (hd i (by omega) a ha)

end OAI.NumberTheory.Transcendence.Resolution
