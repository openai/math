module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Diagonal

/-!
# Connectivity of diagonal galleries
-/

@[expose] public section

noncomputable section

/-! ## Rotating a plateau -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n : ℕ} {V : Type}

structure Plateau (D : Diagram V) (A : V → Vec n) (i j : Fin n) (P : Set V)
    (wall : ℤ) : Prop where
  level (v) : v ∈ P → A v i - A v j = wall+1
  enter (v) : v ∉ P → D.s v ∈ P → A v i - A v j = wall
  leave (v) : v ∈ P → D.s v ∉ P → A (D.s v) i - A (D.s v) j = wall
  cut : ∃ c ∉ P, ∀ v ∈ P, D.s.SameCycle c v

namespace Plateau

variable {D : Diagram V} {A : V → Vec n} {i j : Fin n} {P : Set V} {wall : ℤ}

lemma phase [Finite V] (h : Plateau D A i j P wall) :
    ∃ e : V → ℕ, ∀ v ∈ P, D.s v ∈ P → e (D.s v) = D.twist v + e v := by
  classical
  obtain ⟨c, hc, cyc⟩ := h.cut
  have ex v : ∃ l : ℕ, v ∈ P → (D.s ^ l) c = v := by
    by_cases hv : v ∈ P
    · obtain ⟨l, hl⟩ := (cyc v hv).exists_nat_pow_eq
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun hv' => (hv hv').elim⟩
  let f v := Nat.find (ex v)
  have spec v : v ∈ P → (D.s ^ f v) c = v := Nat.find_spec (ex v)

  refine ⟨fun v => ∑ l ∈ Finset.range (f v), D.twist ((D.s ^ l) c), ?_⟩
  intro v hv hw
  have key : f (D.s v) = f v + 1 := by
    refine le_antisymm (Nat.find_min' (ex _) (fun _ => ?_)) ?_
    · rw [pow_succ', Equiv.Perm.mul_apply, spec v hv]
    · have ht := spec _ hw
      generalize f (D.s v) = l at ht ⊢
      cases l with
      | zero =>
        simp at ht
        exact (hc (ht.symm ▸ hw)).elim
      | succ l =>
        rw [pow_succ', Equiv.Perm.mul_apply] at ht
        exact Nat.succ_le_succ (Nat.find_min' (ex v) (fun _ => D.s.injective ht))
  dsimp only
  rw [key, Finset.sum_range_succ, spec v hv, add_comm]

variable {p : ℕ} [Fact p.Prime] {k R : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]
variable [CommRing R] [PerfectRing R p] [ZeroCast R p] [IsDomain R]

/-- Bump a good step on either side of a plateau boundary. -/
lemma edge (h : Plateau D A i j P wall) (ne : i ≠ j) (v : V)
    (ha : Advance (D.weight v) (A v) (A (D.s v)))
    {x y : Laurent p R} (hx : x.Fil 0) (hy : y.Fil 0)
    (fx : v ∉ P → x = 0) (fy : D.s v ∉ P → y = 0)
    (e : v ∈ P → D.s v ∈ P → x = y) :
    Step (D.weight v) (rotation ne wall x * diag p R (A v))
      (rotation ne wall y * diag p R (A (D.s v))) := by

  have t := (step_diag (p := p) (R := R)).mpr ha
  by_cases hv : v ∈ P <;> by_cases hw : D.s v ∈ P
  · rw [e hv hw]
    exact t.left _
  · rw [fy hw, rotation_zero, one_mul]
    refine (t.left (rotation ne wall x)).right (by simpa using Bound.one) ?_
    rw [rotate_fix ne _ (h.leave v hv hw)]
    simpa using (bound_spin ne hx).inv
  · rw [fx hv, rotation_zero, one_mul]
    refine (t.left (rotation ne wall y)).right ?_ (by simpa using Bound.one)
    rw [rotate_fix ne _ (h.enter v hv hw)]
    simpa using (bound_spin ne hy).inv
  · simpa [fx hv, fy hw]

lemma move [Finite V] (h : Plateau D A i j P wall) (ne : i ≠ j) (w : Window k R)
    {m : ℤ} (ha : Light D m A) {B : V → Vec n}
    (inside : ∀ v ∈ P, B v = lower i j (A v)) (outside : ∀ v ∉ P, B v = A v) :
    Reach D w (2 * |wall| + m) (chain p k A) (chain p k B) := by
  classical
  obtain ⟨e, he⟩ := h.phase
  let x v := if v ∈ P then frob (e v) (Laurent.teich p w.t) else 0
  have hx v : (x v).Fil 0 := by
    by_cases v ∈ P <;> simp [x, *, Laurent.teich_fil]

  let X : Frames n p V R := fun v => rotation ne wall (x v) * diag p R (A v)
  have g : Good D (2 * |wall| + m) X := by
    constructor
    · exact fun v => (bound_rotation ne wall (hx v)).mul (ha.good.bound v)
    intro v
    unfold X
    rw [map_mul, map_diag, map_rotation]
    apply h.edge ne v (ha.step v) (fil_frob.mpr (hx _)) (hx _)
    · exact fun hv => by simp [x, hv]
    · exact fun hv => by simp [x, hv]
    · exact fun hv hw => by simp [x, hv, hw, he v hv hw, frob_add]
  have l : Gauge.map (Laurent.map w.left) X = chain p k A := by
    funext v
    by_cases v ∈ P <;>
      simp [gauge_map_apply, X, x, *, chain, map_rotation, map_frob, w.left_t]
  rw [← l]
  refine .trans (.path X g) (.gauge (g.map _) fun v => ?_)
  simp only [gauge_map_apply, X, chain, map_mul, map_rotation, map_diag]
  by_cases hv : v ∈ P
  · simp only [inside v hv, x, ite_eq_left hv, map_frob, Laurent.map_teich, w.right_t, map_one]
    rw [rotate_diag ne (h.level v hv)]
    simpa using (bound_spin ne (Laurent.one_fil (p := p) (R := k))).inv
  · simpa [x, hv, outside v hv] using Bound.one

end Plateau
end OAI.NumberTheory.Langlands.LatticeModifications.ADLV

/-! ## Flattening diagonal paths -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

namespace Descent

variable {n : ℕ} {V : Type} {D : Diagram V} {m : ℤ} {A : V → Vec n}
  {a b : Vec n} {i j r : Fin n}

def near (a b : Vec n) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → |a i - b i| + |a j - b j| ≤ 1

lemma near.symm (h : near a b) : near b a := fun {i j} ne => by
  rw [abs_sub_comm (b i), abs_sub_comm (b j)]
  exact h ne

lemma near_of_le (hab : a ≤ b) (h : total b - total a ≤ 1) : near a b := by
  intro i j ne
  rw [abs_sub_comm (a i), abs_sub_comm (a j), abs_of_nonneg (sub_nonneg.mpr (hab i)),
    abs_of_nonneg (sub_nonneg.mpr (hab j))]
  refine le_trans ?_ h
  unfold total
  rw [← Finset.sum_sub_distrib, ← Finset.sum_pair (f := fun k => b k - a k) ne]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun k _ _ => sub_nonneg.mpr (hab k)

lemma edge_near (d : D.Sound) (h : Light D m A) (v : V) :
    near (A v) (A (D.s v)) := by
  obtain ⟨f, r, e⟩ := h.step v
  obtain ⟨l, u⟩ := abs_le.mp (d.small v)
  rcases le_total 0 (D.weight v) with s|s
  · exact near_of_le (f s) (by omega)
  · exact (near_of_le (r s) (by omega)).symm

def debt (r : Fin n) (a : Vec n) := mass a - |a r|

def Gain (r i j : Fin n) (a : Vec n) : Prop :=
  (j = r ∧ 0 < a i) ∨ (i = r ∧ a j < 0)

lemma Gain.decrease (ne : i ≠ j) (g : Gain r i j a) :
    mass (lower i j a) ≤ mass a ∧ debt r (lower i j a) < debt r a := by
  have e : mass (lower i j a) - mass a =
      (|a i - 1| - |a i|) + (|a j + 1| - |a j|) := by
    rw [mass, mass, ← Finset.sum_sub_distrib, ← Finset.sum_subset (s₁ := {i, j})
      (Finset.subset_univ _), Finset.sum_pair ne]
    · simp [lower, basis, ne, ne.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [lower, basis, hk]
  unfold debt
  have li : lower i j a i = a i - 1 := by simp [lower, basis, ne]
  have lj : lower i j a j = a j + 1 := by simp [lower, basis, ne.symm]
  rcases g with ⟨rfl, g⟩ | ⟨rfl, g⟩
  · rw [lj]; simp only [abs_eq_max_neg] at e ⊢; omega
  · rw [li]; simp only [abs_eq_max_neg] at e ⊢; omega

def height (i j : Fin n) (a : Vec n) := a i - a j

lemma Gain.boundary (ne : i ≠ j) (g : Gain r i j a) (h : near a b)
    (hb : Gain r i j b → height i j b < height i j a) :
    height i j b = height i j a - 1 := by
  have d := h ne
  simp only [abs_eq_max_neg] at d
  unfold height at *
  unfold Gain at *
  omega

lemma changed (ne : i ≠ j) (h : near a b) (e : height i j a = height i j b) :
    a i = b i ∧ a j = b j := by
  have d := h ne
  simp only [abs_eq_max_neg] at d
  unfold height at e
  omega

lemma find_gain (d : D.Sound) (h : Light D m A) {v : V}
    (ne : i ≠ r) (nz : A v i ≠ 0) :
    ∃ z t i j, D.s.SameCycle z t ∧ i ≠ j ∧ Gain r i j (A t) ∧
      height i j (A z) ≠ height i j (A (D.s z)) := by
  obtain ⟨k, hk⟩ := d.active v
  let z := (D.s ^ k) v
  have cycle : D.s.SameCycle z v :=
    (Equiv.Perm.SameCycle.refl _ _).pow_right.symm
  have e := (h.step z).diff
  have hne : A z ≠ A (D.s z) := by
    intro eq
    rw [eq, sub_self] at e
    exact hk e.symm
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
  obtain ⟨t, l, ct, lr, hz, hl⟩ :
      ∃ t l, D.s.SameCycle z t ∧ l ≠ r ∧ A t l ≠ 0 ∧ (l = c ∨ r = c) := by
    by_cases hr : r = c
    · exact ⟨v, i, cycle, ne, nz, .inr hr⟩
    by_cases nz' : A z c ≠ 0
    · exact ⟨z, c, .refl _ _, Ne.symm hr, nz', .inl rfl⟩
    · exact ⟨_, c, (Equiv.Perm.SameCycle.refl _ _).apply_right,
        Ne.symm hr, fun eq => nz' (eq ▸ hc), .inl rfl⟩

  have mv : height l r (A z) ≠ height l r (A (D.s z)) := by
    intro eq
    have hh := changed lr (edge_near d h z) eq
    rcases hl with rfl|rfl
    · exact hc hh.1
    · exact hc hh.2
  rcases lt_or_gt_of_ne hz with neg|pos
  · exact ⟨z, t, r, l, ct, lr.symm, .inr ⟨rfl, neg⟩, by unfold height at mv ⊢; omega⟩
  · exact ⟨z, t, l, r, ct, lr, .inl ⟨rfl, pos⟩, mv⟩

variable [Fintype V]

lemma find_plateau (d : D.Sound) (h : Light D m A) {v : V}
    (ine : i ≠ r) (nz : A v i ≠ 0) :
    ∃ i j P wall, i ≠ j ∧ Plateau D A i j P wall ∧ |wall| ≤ 2*m+1 ∧
      P.Nonempty ∧ ∀ u ∈ P, Gain r i j (A u) := by
  classical
  obtain ⟨z, t, i, j, ct, ne, gt, mv⟩ := find_gain d h ine nz
  let c := D.s.SameCycle z
  let ok u := c u ∧ Gain r i j (A u)
  let f u := height i j (A u)
  obtain ⟨a, ga, ma⟩ : ∃ a, ok a ∧ ∀ u, ok u → f u ≤ f a := by
    simpa using (Finset.univ.filter ok).exists_max_image f
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ct, gt⟩⟩
  let P : Set V := {u | ok u ∧ f u = f a}
  refine ⟨i, j, P, f a - 1, ne, ?_, ?_, ⟨a, ga, rfl⟩, fun _ hu => hu.1.2⟩

  · have cyc (u : V) : D.s.SameCycle u (D.s u) :=
      (Equiv.Perm.SameCycle.refl _ _).apply_right
    have boundary {u v} (gu : u ∈ P) (gv : v ∉ P)
        (n : near (A u) (A v)) (cuv : D.s.SameCycle u v) : f v = f a - 1 := by
      rw [← gu.2]
      refine Gain.boundary ne gu.1.2 n fun hy => ?_
      have okv : ok v := ⟨gu.1.1.trans cuv, hy⟩
      change f v < f u
      rw [gu.2]
      exact lt_of_le_of_ne (ma v okv) fun e => gv ⟨okv, e⟩
    refine ⟨fun u gu => ?_,
      fun u hu hv => boundary hv hu (edge_near d h u).symm (cyc u).symm,
      fun u hu hv => boundary hu hv (edge_near d h u) (cyc u), ?_⟩
    · rw [sub_add_cancel]
      exact gu.2
    · by_cases hz : z ∈ P
      · exact ⟨D.s z, fun hz' => mv (hz.2.trans hz'.2.symm),
          fun _ gu => (cyc z).symm.trans gu.1.1⟩
      · exact ⟨z, hz, fun _ gu => gu.1.1⟩
  · have hi := abs_le.mp ((abs_le_mass _ i).trans (h.bound a))
    have hj := abs_le.mp ((abs_le_mass _ j).trans (h.bound a))
    dsimp [f, height]
    rw [abs_le]
    omega

omit [Fintype V] in
lemma single (r : Fin n) {a : Vec n} (h : ∀ i, i ≠ r → a i = 0) :
    basis r (total a) = a := by
  have ha : total a = a r :=
    Fintype.sum_eq_single r h
  funext i
  by_cases hi : i = r
  · subst i; simp [basis, ha]
  · simp [basis, hi, h]

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {k R : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]
variable [CommRing R] [PerfectRing R p] [ZeroCast R p] [IsDomain R]

lemma normalize (d : D.Sound) (hm : 0 ≤ m) (w : Window k R) (r : Fin n) (h : Light D m A) :
    Reach D w (5*m + 2) (chain p k A)
      (chain p k (fun v => basis r (total (A v)))) := by
  classical
  let len (B : V → Vec n) := (∑ v : V, debt r (B v)).toNat
  induction aeq : len A using Nat.strong_induction_on generalizing A with
  | h l ih =>
    by_cases e : ∀ v i, i ≠ r → A v i = 0
    · rw [show (fun v => basis r (total (A v))) = A from funext fun v => single r (e v)]
      exact .refl (h.good.mono (by omega))
    push Not at e
    obtain ⟨v, c, ne, nz⟩ := e
    obtain ⟨i, j, P, z, nij, g, mz, ⟨u, hu⟩, gain⟩ := find_plateau d h ne nz

    let B v := if v ∈ P then lower i j (A v) else A v
    have t := g.move (p := p) nij w h (B := B)
      (fun _ hv => ite_eq_left hv) (fun _ hv => ite_eq_right hv)
    have tot v : total (A v) = total (B v) := by
      simpa [chain, degree_diag] using t.endpoints.2.2 v
    have hb : Light D m B := by
      refine ⟨t.endpoints.2.1.advance, fun v => le_trans ?_ (h.bound v)⟩
      dsimp only [B]
      split
      · rename_i hv
        exact ((gain v hv).decrease nij).1
      · exact le_rfl
    have bl : len B < l := by
      have dec v (hv : v ∈ P) : debt r (B v) < debt r (A v) := by
        simpa [B, hv] using ((gain v hv).decrease nij).2
      have s : (∑ v, debt r (B v)) < ∑ v, debt r (A v) := by
        refine Finset.sum_lt_sum (fun v _ => ?_) ⟨u, Finset.mem_univ _, dec u hu⟩
        by_cases hv : v ∈ P
        · exact (dec v hv).le
        · simp [B, hv]
      have nn : 0 ≤ ∑ v, debt r (B v) :=
        Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (abs_le_mass _ _)
      dsimp [len] at *
      omega
    simp_rw [tot]
    exact (t.mono (by omega)).trans (ih _ bl hb rfl)

lemma connect [NeZero n] (d : D.Sound) (hm : 0 ≤ m) (w : Window k R)
    {B : V → Vec n} (h : Light D m A) (g : Light D m B)
    (tot : ∀ v, total (A v) = total (B v)) :
    Reach D w (5*m + 2) (chain p k A) (chain p k B) := by
  have t := normalize (p := p) d hm w 0 h
  simp_rw [tot] at t
  exact t.trans (normalize d hm w 0 g).symm

end Descent
end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
