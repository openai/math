module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Split

/-!
# Toric subdivision for comparing Laurent monomials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology

open Geo
open scoped ContDiff

variable {n : ℕ}

/-- One branch of blowing up a coordinate pair. -/
def blow (i j : Fin n) (x : BoxSpace n) : BoxSpace n :=
  Function.update x j (x i * x j)

variable {i j : Fin n}

lemma blow_coord (i j k : Fin n) : Ready (fun x => blow i j x k) := by
  by_cases e : k = j
  · simpa [blow, e] using (Ready.coord i).mul (Ready.coord j)
  · simpa [blow, e] using Ready.coord k

lemma blow_smooth (i j : Fin n) : ContDiffOn ℝ ω (blow i j) box :=
  contDiffOn_pi.mpr fun _ => (blow_coord ..).smooth

lemma blow_sa (i j : Fin n) : SA ∅ (blow i j) := by
  apply SA.pi
  intro k
  by_cases e : k = j <;> simp [blow, e] <;> sadef

open Matrix in
lemma det_eye {A : Matrix (Fin n) (Fin n) ℝ} (j)
    (h : ∀ k ≠ j, ∀ l, A k l = if k = l then 1 else 0) : A.det = A j j := by
  let M : Matrix (Fin n) (Fin n) ℝ := 1
  have he : A = M.updateRow j (∑ k, A j k • M k) := by
    ext k l
    by_cases e : k = j
    · simp [e, M, one_apply]
    · simp [e, M, one_apply, h k e]
  nth_rw 1 [he]
  rw [det_updateRow_sum]
  simp [M]

lemma blow_jac (hij : i ≠ j) {x} (hx : x ∈ box) : jac (blow i j) x = x i := by
  have hd := ((blow_smooth i j).contDiffAt (open_box.mem_nhds hx)).differentiableAt (by simp)
  rw [← jm_det, det_eye j, jm_apply hd]
  · simp [blow, hij]
  · intro k hk l
    rw [jm_apply hd]
    by_cases e : k = l
    · subst l; simp [blow, hk]
    · simp [blow, hk, e]

lemma blow_lt (hij : i ≠ j) {x} (hx : x ∈ box) :
    blow i j x j < blow i j x i := by
  simpa [blow, hij] using mul_lt_of_lt_one_right (box_pos hx i) (mem_box.mp hx j).2

lemma blow_change (hij : i ≠ j) : Change (blow i j) := by
  refine ⟨⟨blow_sa .., blow_smooth i j, fun x hx => (blow_jac hij hx).symm ▸ (box_pos hx i).ne', ?_⟩,
    ?_, (Ready.coord i).congr (fun x hx => (blow_jac hij hx).symm), blow_coord i j⟩
  · intro x hx y _ he
    have h (k) (hk : k ≠ j) : x k = y k := by simpa [blow, hk] using congrFun he k
    ext k
    by_cases e : k = j
    · subst k
      apply mul_left_cancel₀ (box_pos hx i).ne'
      simpa [blow, ← h i hij] using congrFun he j
    exact h k e
  · intro x hx
    refine mem_box.mpr fun k => ?_
    by_cases e : k = j
    · subst k
      simp [blow]
      exact ⟨mul_pos (box_pos hx i) (box_pos hx j),
        (mul_lt_of_lt_one_right (box_pos hx i) (mem_box.mp hx j).2).trans (mem_box.mp hx i).2⟩
    · simpa [blow, e] using mem_box.mp hx k

lemma mem_blow_closure (hij : i ≠ j) {x} (hx : x ∈ box) (h : x j ≤ x i) :
    x ∈ closure (blow i j '' box) := by
  let y := Function.update x j (x j / x i)
  have hy : y ∈ closure box := by
    rw [closure_box, mem_tile]
    intro k
    by_cases e : k = j
    · simpa [y, e] using And.intro (div_nonneg (box_pos hx j).le (box_pos hx i).le)
        ((div_le_one (box_pos hx i)).mpr h)
    · simpa [y, e] using mem_tile.mp (box_tile hx) k
  have he : blow i j y = x := by simp [blow, y, hij, mul_div_cancel₀ _ (box_pos hx i).ne']
  have hc : Continuous (blow i j) := by unfold blow; fun_prop
  rw [← he]
  exact mem_closure_image hc.continuousAt hy

lemma split_blow {P : MapBox n → Prop} (hij : i ≠ j)
    (h : Split box (fun σ => P (blow i j ∘ σ)))
    (h' : Split box (fun σ => P (blow j i ∘ σ))) : Split box P := by
  let t : Bool → MapBox n := fun b => cond b (blow j i) (blow i j)
  have hc (b) : Change (t b) := by
    cases b
    · exact blow_change hij
    · exact blow_change hij.symm
  have cov : Cover box t := by
    refine ⟨fun b => (hc b).chart, fun b => (hc b).maps, ?_, ?_⟩
    · have sep {x y} (hx : x ∈ box) (hy : y ∈ box) : blow i j x ≠ blow j i y := by
        intro e
        have := blow_lt hij hx
        rw [e] at this
        exact this.not_gt (blow_lt hij.symm hy)
      rintro (_|_) (_|_) x y hx hy e
      · rfl
      · exact (sep hx hy e).elim
      · exact (sep hy hx e.symm).elim
      · rfl
    · intro x hx
      rw [closure_iUnion_of_finite]
      rcases le_total (x j) (x i) with hj|hi
      · exact mem_iUnion.mpr ⟨false, mem_blow_closure hij hx hj⟩
      · exact mem_iUnion.mpr ⟨true, mem_blow_closure hij.symm hx hi⟩
  exact cov.split (by rintro (_|_) <;> assumption)

lemma laur_blow (d : Fin n → ℤ) (i j) {x} (hx : x ∈ box) :
    laur d (blow i j x) = laur (d + Pi.single i (d j)) x := by
  rw [laur_add _ _ hx, laur_single]
  unfold laur
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j), mul_assoc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    simp [blow, (Finset.mem_erase.mp hk).1]
  · simp [blow, mul_zpow, mul_comm]

lemma blow_gate (i j k : Fin n) : Gate (fun x => blow i j x k) := by
  by_cases e : k = j
  · simpa [blow, e] using (Gate.coord i).mul (Gate.coord j)
  · simpa [blow, e] using Gate.coord k

variable {f g : BoxSpace n → ℝ} {d : Fin n → ℤ}

lemma Order.comp_blow (hf : Order d f) (hij : i ≠ j) :
    Order (d + Pi.single i (d j)) (f ∘ blow i j) := by
  have hb := (blow_change hij).maps
  have ht : MapsTo (blow i j) tile tile := by
    rw [← closure_box]
    exact hb.closure (by unfold blow; fun_prop)
  obtain ⟨u, hu, hn, he⟩ := hf
  exact ⟨_, hu.comp (blow_gate i j) ht, fun _ hx => hn _ (ht hx),
    fun x hx => by rw [← laur_blow d i j hx]; exact he _ (hb hx)⟩

/-- Extended graph of an order vector: also allow values strictly between
its minimum and maximum. The termination metric is its cardinality. -/
private def weight (d : Fin n → ℤ) : Set (Fin n × ℤ) :=
  {p | p.2 = d p.1 ∨ ∃ i j, d i < p.2 ∧ p.2 < d j}

private lemma weight_drop {l r : Fin n} (hl : ∀ k, d l ≤ d k) (hr : ∀ k, d k ≤ d r)
    (hi : i = l ∨ i = r) (hs : d l < d i + d j ∧ d i + d j < d r) :
    (weight (d + Pi.single i (d j))).ncard < (weight d).ncard := by
  let e := d + Pi.single i (d j)
  have he (k) : d l ≤ e k ∧ e k ≤ d r := by
    by_cases h : k = i
    · simpa [e, h] using And.intro hs.1.le hs.2.le
    · simpa [e, Pi.single_eq_of_ne h] using And.intro (hl k) (hr k)
  have hf : (weight d).Finite := by
    apply (finite_univ.prod (finite_Icc (d l) (d r))).subset
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    rcases hp with h|⟨a, b, ha, hb⟩
    · rw [h]; exact ⟨hl _, hr _⟩
    · exact ⟨(hl _).trans ha.le, hb.le.trans (hr _)⟩
  change (weight e).ncard < _
  refine ncard_lt_ncard ⟨?_, ?_⟩ hf
  · intro p hp
    rcases hp with h|⟨a, b, ha, hb⟩
    · by_cases hki : p.1 = i
      · exact .inr ⟨l, r, by simpa [h, hki, e] using hs⟩
      · exact .inl (by simpa [e, Pi.single_eq_of_ne hki] using h)
    · exact .inr ⟨l, r, (he a).1.trans_lt ha, hb.trans_le (he b).2⟩
  · intro h
    have : (i, d i) ∈ weight e := h (.inl rfl)
    change d i = e i ∨ (∃ a b, e a < d i ∧ d i < e b) at this
    rcases this with hi'|⟨a, b, ha, hb⟩
    · simp only [e, Pi.add_apply, Pi.single_eq_same] at hi'
      rcases hi with rfl|rfl <;> omega
    · rcases hi with rfl|rfl
      · exact ha.not_ge (he a).1
      · exact hb.not_ge (he b).2

private lemma order_compare (h : Order d (fun x => f x / g x)) (hd : 0 ≤ d) :
    Compare f g := by
  obtain ⟨C, hC⟩ := h.bdd hd
  refine .inl (box_O.mpr ⟨C, fun x hx => ?_⟩)
  have hg : g x ≠ 0 := fun e => h.ne hx (by simp [e])
  exact (div_le_iff₀ (abs_pos.mpr hg)).mp (by rw [← abs_div]; exact hC x hx)

lemma Compare.symm (h : Compare f g) : Compare g f := Or.symm h

private lemma split_order (h : Order d (fun x => f x / g x)) :
    Split box fun τ => Change τ ∧ Compare (f ∘ τ) (g ∘ τ) := by
  induction m : (weight d).ncard using Nat.strong_induction_on generalizing d f g with
  | h m₀ ih =>
  by_cases hd : ∀ i, 0 ≤ d i
  · exact split_id ⟨change_id, order_compare h hd⟩
  by_cases hd' : ∀ i, d i ≤ 0
  · have h' : Order (-d) (fun x => g x / f x) := by simpa using h.inv
    exact split_id ⟨change_id, (order_compare h' (fun i => neg_nonneg.mpr (hd' i))).symm⟩
  push Not at hd hd'
  obtain ⟨l₀, hl₀⟩ := hd
  obtain ⟨r₀, hr₀⟩ := hd'
  have : Nonempty (Fin n) := ⟨l₀⟩
  obtain ⟨l, hl⟩ := Finite.exists_min d
  obtain ⟨r, hr⟩ := Finite.exists_max d
  have hl' := (hl _).trans_lt hl₀
  have hr' := hr₀.trans_le (hr _)
  have step {i j : Fin n} (hij : i ≠ j) (hw : (weight (d + (Pi.single i (d j) : Fin n → ℤ))).ncard <
      (weight d).ncard) :
      Split box fun σ => Change (blow i j ∘ σ) ∧ Compare (f ∘ blow i j ∘ σ) (g ∘ blow i j ∘ σ) :=
    (ih _ (hw.trans_eq m) (d := d + (Pi.single i (d j) : Fin n → ℤ))
      (f := f ∘ blow i j) (g := g ∘ blow i j) (h.comp_blow hij) rfl).mono
      fun _ _ _ hh => ⟨(blow_change hij).comp hh.1, hh.2⟩
  have hlr : l ≠ r := by rintro rfl; exact hl'.not_gt hr'
  exact split_blow hlr
    (step hlr (weight_drop hl hr (.inl rfl) (by omega)))
    (step hlr.symm (weight_drop hl hr (.inr rfl) (by omega)))

lemma compare_zero (hf : ∀ x ∈ box, f x = 0) : Compare f g :=
  .inl (box_O.mpr ⟨0, fun x hx => by simp [hf x hx]⟩)

lemma split_compare (hf : Ready f) (hg : Ready g) :
    Split box fun τ => Change τ ∧ Compare (f ∘ τ) (g ∘ τ) := by
  rcases hf with h|⟨d, h⟩
  · exact split_id ⟨change_id, compare_zero h⟩
  rcases hg with h'|⟨e, h'⟩
  · exact split_id ⟨change_id, (compare_zero h').symm⟩
  exact split_order (d := d + -e) (by simpa [div_eq_mul_inv] using h.mul h'.inv)

lemma split_compare_many {ι : Type*} [Finite ι] {f g : ι → BoxSpace n → ℝ}
    (hf : ∀ i, Ready (f i)) (hg : ∀ i, Ready (g i)) :
    Split box fun τ => Change τ ∧ ∀ i, Compare (f i ∘ τ) (g i ∘ τ) := by
  classical
  suffices ∀ s : Finset ι, Split box fun τ =>
      Change τ ∧ ∀ i ∈ s, Compare (f i ∘ τ) (g i ∘ τ) by
    let inst := Fintype.ofFinite ι
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact split_id ⟨change_id, by simp⟩
  | @insert i s _ ih =>
    apply ih.bind
    rintro τ _ _ ⟨ht, h⟩
    apply (split_compare (ht.pull (hf i)) (ht.pull (hg i))).mono
    rintro σ _ hm ⟨hs, hc⟩
    refine ⟨ht.comp hs, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨hc, fun j hj => (h j hj).comp hm⟩

open Polynomial

lemma split_eval {ι : Type*} [Finite ι] {P : ι → BoxSpace n → ℝ[X]} {d : ι → ℕ}
    (hd : ∀ i x, (P i x).natDegree ≤ d i)
    (hp : ∀ i (k : Fin (d i+1)), Ready (fun x => (P i x).coeff k))
    (hf : ∀ i, ∀ x ∈ box, Firm (P i x) 2) :
    Split box fun τ => Change τ ∧ ∀ i, Ready (fun x => (P i (τ x)).eval 1) := by
  let κ := Σ i, Fin (d i+1) × Fin (d i+1)
  apply (split_compare_many (fun t : κ => hp t.1 t.2.1) (fun t => hp t.1 t.2.2)).mono
  rintro τ _ hm ⟨ht, h⟩
  refine ⟨ht, fun i => ?_⟩
  have hc : Clear (d i) (P i ∘ τ) :=
    ⟨fun _ _ => hd i _, fun k => ht.pull (hp i k), fun k l => h ⟨i, k, l⟩⟩
  exact hc.eval (fun _ hx => hf i _ (hm hx))

end OAI.NumberTheory.Transcendence.Rect
