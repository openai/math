module

public import OAI.NumberTheory.Langlands.Traffic
import OAI.ArithmeticGeometry.Langlands.Swap.SwapBuckets

/-!
# Sparse swap lemma

If `r` is a reading and `σ` is an involution, each cell meeting ≤ D cells after
the swap, one can go from `r` to `r.comap σ` by six steps along comparable readings,
each step of mass-difference ≤ log(2D), provided 2D divides the common cell size.

Proof idea: separate the flows between cells into bulk and residue modulo
m := (cell size)/(2D). First swap just the residue: this can be implemented by chopping
each cell into 2D buckets of size m and moving within paired-up buckets (assign one pair per
edge). The swaps left over have flows divisible by m; i.e. one has common refinement of
cell size m.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Reading

open Combinatorics.Langlands

variable {Ω Ω' : Type}

def Step (b : ℝ) (r s : Reading Ω) : Prop :=
  r ≤ s ∧ s.part.mass - r.part.mass ≤ b

def Six (b : ℝ) (r s : Reading Ω) : Prop :=
  ∃ a c d e f, Step b r a ∧ Step b c a ∧ Step b c d ∧ Step b e d ∧ Step b e f ∧ Step b s f

variable [Finite Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem size_comap [Finite Ω'] [Nonempty Ω'] (r : Reading Ω) (e : Ω' ≃ Ω) :
    (r.comap e).part.size = r.part.size := by
  rw [← (r.comap e).balanced.cell_eq Classical.ofNonempty, part_comap,
    Partn.ncard_cell_comap_equiv, r.balanced.cell_eq]

theorem Step.of_size {r s : Reading Ω} {d : ℕ} (hd : 0 < d)
    (hle : r ≤ s) (hr : r.part.size ≤ d * s.part.size) :
    Step (Real.log d) r s := by
  refine ⟨hle, ?_⟩
  have h : r.hidden ≤ Real.log d + s.hidden := by
    rw [hidden, hidden, ← log_nat_mul hd s.balanced.size_pos]
    exact log_nat_mono hr
  linarith [r.mass_add_hidden, s.mass_add_hidden]

variable (r : Reading Ω) {σ : Equiv.Perm Ω} {D m : ℕ}

open ArithmeticGeometry.Langlands.Swap

omit [Nonempty Ω] in
private theorem neighbor_bound (i : r.part.Label) :
    ((r.part.label ∘ σ) '' {x | r.part.label x = i}).ncard ≤ r.degree (r.comap σ) := by
  let s := r.comap σ
  let g : s.part.Label → r.part.Label := Partn.descend (r.part.label ∘ σ)
    (Partn.le_def.mpr fun _ _ h => Partn.label_eq.mpr h)
  obtain ⟨x, rfl⟩ := r.part.label_surjective i
  calc
    _ = (g '' (r.meets s x)).ncard := by
      change ((r.part.label ∘ σ) '' r.part.fiber _).ncard = _
      rw [meets, Partn.fiber_label, Set.image_image]
      rfl
    _ ≤ _ := (Set.ncard_image_le (Set.toFinite _)).trans (r.ncard_meets_le s x)

private theorem bulk_refine (R : Residue r.part.label σ m) (hm : m ∣ r.part.size)
    (ρ : Equiv.Perm Ω) (hr : ∀ x ∈ R.moved, ρ x = σ x) (hr' : ∀ x ∉ R.moved, ρ x = x) :
    ∃ v : Reading Ω, v.part.size = m ∧ r.comap ρ ≤ v ∧ r.comap σ ≤ v := by
  let f := r.part.label ∘ ρ
  let g := r.part.label ∘ σ
  have hg j : m ∣ {x | g x = j}.ncard := by
    obtain ⟨x, rfl⟩ := r.part.label_surjective.comp σ.surjective j
    have : {y | g y = (r.part.label ∘ σ) x} = (r.comap σ).part.cell x := by
      ext; simp [g, Partn.same_comm]
    rwa [this, (r.comap σ).balanced.cell_eq, size_comap]
  have ho i j (hij : i ≠ j) : m ∣ {x | f x = i ∧ g x = j}.ncard := by
    have : {x | f x = i ∧ g x = j} = {x | r.part.label x = i ∧ g x = j} \ R.moved := by
      ext x
      by_cases h : x ∈ R.moved
      · have : f x = g x := congrArg r.part.label (hr x h)
        simp [h, this]
        exact fun h1 h2 => hij (h1.symm.trans h2)
      · simp [h, f, hr' x h]
    rw [this]
    exact R.bulk i j hij
  obtain ⟨v, hv, hv'⟩ := exists_refine (m := m) (fun x => (f x, g x)) (by
    rintro ⟨i,j⟩
    simpa using dvd_all f g hg ho i j)
  have h x y (h : v.part.same x y) : f x = f y ∧ g x = g y :=
    Prod.mk.inj (Partn.le_def.mp hv h)
  exact ⟨v, hv', le_def.mpr (Partn.le_def.mpr fun x y hx =>
      (Partn.label_eq (p := r.part)).mp (h x y hx).1),
    le_def.mpr (Partn.le_def.mpr fun x y hx =>
      (Partn.label_eq (p := r.part)).mp (h x y hx).2)⟩

theorem six_swap (hs : Function.Involutive σ)
    (hd : r.degree (r.comap σ) ≤ D) (hdiv : 2 * D ∣ r.part.size) :
    Six (Real.log (2 * D : ℕ)) r (r.comap σ) := by
  classical
  obtain ⟨m, hsize⟩ := hdiv
  have hm : 0 < m := Nat.pos_of_mul_pos_left (by rw [← hsize]; exact r.balanced.size_pos)
  have hD : 0 < D := lt_of_lt_of_le (degree_pos _ _) hd
  let : LinearOrder r.part.Label := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨R⟩ := residue r.part.label hs hm
  obtain ⟨t, c, ht, hc, hrt, hct, hinv⟩ := bucket hs R hm hD
    (fun i => (r.balanced.fiber_eq i).trans hsize)
    (fun i => (neighbor_bound r i).trans hd)
  rw [Partn.ofFun_label] at hrt
  let p (x : Ω) := if x ∈ R.moved then σ x else x
  have hp : Function.Involutive p := by
    intro x
    by_cases h : x ∈ R.moved
    · simp [p, h, R.inv x h, hs x]
    · simp [p, h]
  let ρ := hp.toPerm p
  obtain ⟨v, hv, hv1, hv2⟩ := bulk_refine r R (by rw [hsize]; exact dvd_mul_left _ _) ρ
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right h)
  have hcρ x : c.part.same x (ρ x) := by
    change c.part.same x (p x)
    unfold p
    split
    · exact hinv _ ‹_›
    · exact c.part.refl x
  have hct' : c ≤ t.comap ρ :=
    le_def.mpr (Partn.le_def.mpr fun x y h =>
      (hcρ x).trans ((Partn.le_def.mp (le_def.mp hct) h).trans (hcρ y).symm))
  have hrt' : r.comap ρ ≤ t.comap ρ :=
    le_def.mpr (Partn.le_def.mpr fun _ _ h => Partn.le_def.mp hrt h)
  have hl : 2 * m ≤ 2 * D * m := Nat.mul_le_mul_right m (by omega)
  have hd0 : 0 < 2 * D := by omega
  exact ⟨t, c, t.comap ρ, r.comap ρ, v,
    Step.of_size hd0 (le_def.mpr hrt) (by rw [ht, hsize]),
    Step.of_size hd0 hct (by rwa [hc, ht]),
    Step.of_size hd0 hct' (by rwa [hc, size_comap, ht]),
    Step.of_size hd0 hrt' (by rw [size_comap, size_comap, hsize, ht]),
    Step.of_size hd0 hv1 (by rw [size_comap, hsize, hv]),
    Step.of_size hd0 hv2 (by rw [size_comap, hsize, hv])⟩


private theorem log_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a = Real.log b) : a = b := by
  have : (a : ℝ) = (b : ℝ) := Real.log_injOn_pos (by simpa) (by simpa) h
  exact_mod_cast this

theorem degree_self : r.degree r = 1 := by
  apply log_inj (degree_pos _ _) Nat.one_pos
  rw [Nat.cast_one, Real.log_one]
  exact r.traffic_self

omit [Finite Ω] in
theorem size_bot : (⊥ : Reading Ω).part.size = Nat.card Ω := by
  simp [Partn.size]

variable [Finite Ω'] [Nonempty Ω']

theorem degree_prod (s : Reading Ω) (r' s' : Reading Ω') :
    (r.prod r').degree (s.prod s') = r.degree s * r'.degree s' := by
  apply log_inj (degree_pos _ _) (mul_pos (degree_pos _ _) (degree_pos _ _))
  rw [log_nat_mul (degree_pos _ _) (degree_pos _ _)]
  exact traffic_prod ..

theorem size_prod (r' : Reading Ω') :
    (r.prod r').part.size = r.part.size * r'.part.size := by
  apply log_inj (r.prod r').balanced.size_pos (mul_pos r.balanced.size_pos r'.balanced.size_pos)
  rw [log_nat_mul r.balanced.size_pos r'.balanced.size_pos]
  exact hidden_prod ..

end OAI.NumberTheory.Langlands.Reading
