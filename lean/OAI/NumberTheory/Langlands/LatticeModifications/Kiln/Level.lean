module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Under
import Mathlib.Algebra.BigOperators.Field

/-!
# Normalized comparison with a level
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Supply Vacuum Filter Topology

variable {I : Type} {U : UFrame I} {u v a b : I → ℝ} {x y : ℝ}

def Cap (U : UFrame I) (u a : I → ℝ) (x : ℝ) :=
  AtMost U (fun i => a i / u i) x

def Floor (U : UFrame I) (u a : I → ℝ) (x : ℝ) :=
  Cap U u (fun i => -a i) (-x)

def Level (U : UFrame I) (u a : I → ℝ) (x : ℝ) :=
  Tendsto (fun i => a i / u i) U.f (𝓝 x)

namespace Cap

lemma of_eventually (hu : ∀ i, 0 < u i) (h : ∀ᶠ i in U.f, a i ≤ x * u i) :
    Cap U u a x :=
  fun _ hε => h.mono fun i z =>
    ((div_le_iff₀ (hu i)).mpr z).trans (le_add_of_nonneg_right hε.le)

lemma bound (h : Cap U u a x) (hu : ∀ i, 0 < u i) (hy : x < y) :
    ∀ᶠ i in U.f, a i ≤ y * u i := by
  filter_upwards [h _ (sub_pos.mpr hy)] with i hi
  rw [add_sub_cancel] at hi
  exact (div_le_iff₀ (hu i)).mp hi

lemma add (h : Cap U u a x) (k : Cap U u b y) :
    Cap U u (fun i => a i + b i) (x+y) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i h k
  rw [add_div]
  linarith

lemma add_zero (h : Cap U u a x) (k : Cap U u b 0) :
    Cap U u (fun i => a i + b i) x := (_root_.add_zero x) ▸ h.add k

lemma sub (h : Cap U u a x) (k : Floor U u b y) :
    Cap U u (fun i => a i - b i) (x-y) := by
  simp only [sub_eq_add_neg]
  exact h.add k

lemma mono (h : Cap U u a x) (hy : x ≤ y) : Cap U u a y :=
  fun ε hε => (h ε hε).mono fun _ z => z.trans (add_le_add hy le_rfl)

lemma of_le (h : Cap U u a x) (hu : ∀ i, 0 < u i) (q : ∀ᶠ i in U.f, b i ≤ a i) :
    Cap U u b x := by
  intro ε hε
  filter_upwards [q, h ε hε] with i z hi
  exact (div_le_div_of_nonneg_right z (hu i).le).trans hi

lemma congr (h : Cap U u a x) (k : a =ᶠ[U.f] b) : Cap U u b x := by
  intro ε hε
  filter_upwards [k,h ε hε] with i e z
  rwa [← e]

lemma unit (h : Cap U u a x) (k : u =ᶠ[U.f] v) : Cap U v a x := by
  intro ε hε
  filter_upwards [k,h ε hε] with i e z
  rwa [← e]

lemma sum_zero {ι : Type} [Fintype ι] {c : I → ι → ℝ}
    (h : ∀ j, Cap U u (fun i => c i j) 0) :
    Cap U u (fun i => ∑ j, c i j) 0 := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact .of_forall fun i => by simp [hε.le]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add_zero ih

lemma reindex_iff {J : Type} {V : UFrame J} (r : V.Reindex U) :
    Cap V (fun j => u (r j)) (fun j => a (r j)) x ↔ Cap U u a x :=
  forall_congr' fun ε => forall_congr' fun _ =>
    r.eventually_iff (P := fun i => a i / u i ≤ x + ε)

end Cap

lemma Floor.of_forall (h : ∀ y, y < x → Floor U u a y) : Floor U u a x := by
  intro ε hε
  filter_upwards [h (x-ε/2) (by linarith) _ (half_pos hε)] with i hi
  linarith

lemma Floor.of_eventually (hu : ∀ i, 0 < u i) (h : ∀ᶠ i in U.f, x * u i ≤ a i) :
    Floor U u a x :=
  Cap.of_eventually hu (h.mono fun _ z => by rw [neg_mul]; exact neg_le_neg z)

namespace Level

lemma cap (h : Level U u a x) : Cap U u a x :=
  fun _ hε => h.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))

lemma neg (h : Level U u a x) : Level U u (fun i => -a i) (-x) := by
  simp only [Level, neg_div]
  exact Tendsto.neg h

lemma floor (h : Level U u a x) : Floor U u a x := h.neg.cap

lemma of (h : Cap U u a x) (k : Floor U u a x) : Level U u a x := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [k _ (half_pos (sub_pos.mpr hy))] with i hi
    rw [neg_div] at hi
    linarith
  · intro y hy
    filter_upwards [h _ (half_pos (sub_pos.mpr hy))] with i hi
    linarith

lemma add (h : Level U u a x) (k : Level U u b y) : Level U u (fun i => a i + b i) (x+y) := by
  simp only [Level, add_div]
  exact Tendsto.add h k

lemma sub (h : Level U u a x) (k : Level U u b y) : Level U u (fun i => a i - b i) (x-y) := by
  simp only [Level, sub_div]
  exact Tendsto.sub h k

lemma congr (h : Level U u a x) (k : a =ᶠ[U.f] b) : Level U u b x :=
  Tendsto.congr' (k.mono fun i e => by rw [e]) h

lemma unit (h : Level U u a x) (k : u =ᶠ[U.f] v) : Level U v a x :=
  Tendsto.congr' (k.mono fun i e => by rw [e]) h

lemma sum_const {ι : Type} [Fintype ι] {c : I → ι → ℝ}
    (h : ∀ j, Level U u (fun i => c i j) x) :
    Level U u (fun i => ∑ j, c i j) (Fintype.card ι * x) := by
  simp only [Level, Finset.sum_div]
  simpa using (tendsto_finsetSum Finset.univ fun j _ => h j)

end Level

section transport

variable {J : I → Type} {T : ∀ i, UFrame (J i)} {c e : Sigma J → ℝ}

/-- Bind local comparisons to a global estimate. -/
lemma Under.bind {d : Sigma J → ℝ}
    (h : ∀ᶠ i in U.f, Under (T i) (fun k => e ⟨i,k⟩)
      (fun k => c ⟨i,k⟩) (fun k => d ⟨i,k⟩))
    (hu : ∀ i, 0 < u i) (he : Cap (U.bind T) (fun w => u w.1) e 0)
    (hd : Cap (U.bind T) (fun w => u w.1) d x) :
    Cap (U.bind T) (fun w => u w.1) c x := by
  intro ε hε
  let p := hd.add_zero he
  rw [U.eventually_bind]
  filter_upwards [h,(U.eventually_bind).mp (p _ (half_pos hε))] with i hi b
  filter_upwards [b,hi _ (mul_pos (half_pos hε) (hu i))] with k z y
  rw [div_le_iff₀ (hu i)] at z ⊢
  linarith

lemma Cap.descend (hc : Cap (U.bind T) (fun w => u w.1) c x)
    (he : Cap (U.bind T) (fun w => u w.1) e 0) (hu : ∀ i, 0 < u i)
    (h : ∀ᶠ i in U.f, Under (T i) (fun k => e ⟨i,k⟩) (fun _ => a i) (fun k => c ⟨i,k⟩)) :
    Cap U u a x :=
  (Cap.reindex_iff (U.bindFst T)).mp (Under.bind h hu he hc)

lemma Floor.descend (hc : Floor (U.bind T) (fun w => u w.1) c x)
    (he : Cap (U.bind T) (fun w => u w.1) e 0) (hu : ∀ i, 0 < u i)
    (h : ∀ᶠ i in U.f, Under (T i) (fun k => e ⟨i,k⟩) (fun k => c ⟨i,k⟩) (fun _ => a i)) :
    Floor U u a x :=
  Cap.descend hc he hu (h.mono fun _ z => z.neg)

lemma Level.descend (hc : Level (U.bind T) (fun w => u w.1) c x)
    (he : Cap (U.bind T) (fun w => u w.1) e 0) (hu : ∀ i, 0 < u i)
    (h : ∀ᶠ i in U.f, Close (T i) (fun k => e ⟨i,k⟩) (fun k => c ⟨i,k⟩) (fun _ => a i)) :
    Level U u a x :=
  .of (hc.cap.descend he hu (h.mono fun _ z => z.2))
    (hc.floor.descend he hu (h.mono fun _ z => z.1))

end transport
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
