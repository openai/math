module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hiss

/-!
Clopen gap lemma for path spirit invariance.
If two predicates are decisive with a gap on a dense set and approximable
by continuous tests, connectedness decides everywhere the same branch.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Haunt

variable {T : Type*} {ι : Sort*} {X : Type*} [TopologicalSpace X]

def Divides (f : T → X) (P Q : T → Prop) : Prop :=
  ∃ C D : Set X, IsClosed C ∧ IsClosed D ∧ Disjoint C D ∧
    (∀ t, P t → f t ∈ C) ∧ (∀ t, ¬ Q t → f t ∈ D)

namespace Divides

variable {f : T → X} {P Q : T → Prop}

lemma adjust {P' Q' : T → Prop} (h : Divides f P Q)
    (a : ∀ t, P' t → P t) (b : ∀ t, Q t → Q' t) :
    Divides f P' Q' := by
  obtain ⟨_,_,hc,hd,d,s,t⟩ := h
  exact ⟨_,_,hc,hd,d,fun _ h ↦ s _ (a _ h),fun _ h ↦ t _ (mt (b _) h)⟩

lemma all [Finite ι] {P Q : ι → T → Prop} (h : ∀ i, Divides f (P i) (Q i)) :
    Divides f (fun t ↦ ∀ i, P i t) (fun t ↦ ∀ i, Q i t) := by
  choose C D hc hd d s t using h
  refine ⟨_, _, isClosed_iInter hc, isClosed_iUnion_of_finite hd, ?_,
    fun _ h ↦ Set.mem_iInter.mpr (fun i ↦ s i _ (h i)), ?_⟩
  · exact Set.disjoint_iUnion_right.mpr fun i ↦ (d i).mono_left (Set.iInter_subset _ _)
  · intro x hn
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact Set.mem_iUnion.mpr ⟨i, t i _ hi⟩

lemma full [PreconnectedSpace X] (h : Divides f P Q)
    (df : DenseRange f) (gap : ∀ t, Q t → P t) (base : ∃ t, P t)
    (t : T) : P t := by
  classical
  obtain ⟨C,D,hc,hd,d,s,v⟩ := h
  obtain ⟨t₀, b⟩ := base
  have cov : Set.range f ⊆ C ∪ D := by
    rintro _ ⟨y,rfl⟩
    exact if h : Q y then Or.inl (s y (gap y h)) else Or.inr (v y h)
  apply gap
  by_contra hn
  obtain ⟨_, _, h₁, h₂⟩ := isPreconnected_closed_iff.mp isPreconnected_univ C D hc hd
    (fun _ _ ↦ closure_minimal cov (hc.union hd) (df _)) ⟨_, trivial, s t₀ b⟩ ⟨_, trivial, v t hn⟩
  exact Set.disjoint_left.mp d h₁ h₂

lemma test {g : X → ℝ} (hg : Continuous g) {a b : ℝ} (lt : a < b)
    (p : ∀ t, P t → g (f t) ≤ a)
    (q : ∀ t, ¬ Q t → b ≤ g (f t)) : Divides f P Q := by
  refine ⟨_, _, isClosed_le hg continuous_const, isClosed_le continuous_const hg, ?_, p, q⟩
  exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt.not_ge (le_trans (a := b) h₂ h₁)

end Divides

lemma contraction [PreconnectedSpace X] {f : T → X} (df : DenseRange f)
    (P : ℝ → T → Prop) (mono : ∀ {a b : ℝ}, a ≤ b → ∀ t, P a t → P b t)
    (divides : ∀ {a b}, 0 < a → a < b → Divides f (P a) (P b))
    (base : ∀ {a}, 0 < a → ∃ t, P a t)
    {C : ℝ} (hc : 0 < C) {p : ℕ} (hp : 2 ≤ p)
    (step : ∀ {a}, 0 < a → ∀ t, P a t → P (C * a^p) t)
    {a} (ha : 0 < a) (t : T) : P a t := by
  obtain ⟨b,hb,h⟩ := exists_between (lt_min ha (lt_min zero_lt_one (one_div_pos.mpr hc)))
  obtain ⟨ba,b1,bC⟩ := (show b < a ∧ b < 1 ∧ b < 1/C by simpa only [lt_min_iff] using h)
  have pos := mul_pos hc (pow_pos hb p)
  have lt : C * b^p < b := calc
    _ ≤ C * b^2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le b1.le hp) hc.le
    _ = b * (b * C) := by rw [pow_two, mul_comm C, mul_assoc]
    _ < b := mul_lt_of_lt_one_right hb ((lt_div_iff₀ hc).mp bC)
  exact mono (lt.trans ba).le t ((divides pos lt).full df (step hb) (base pos) t)

open _root_.OAI.NumberTheory.Langlands.Witt
open scoped Witt.Bounded.SupNorm

variable {p : ℕ} [Fact p.Prime] {K A : Type}
  [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "B" => WB p K
local notation "M" => MF p K

/-- In the closed r-neighborhood (witness required) of WB in MF. -/
def Near (r : ℝ) (x : M) : Prop := ∃ y : B, ‖x - MF.ofWB y‖ ≤ r

namespace Near

open AlgebraicGeometry.Langlands

lemma mono {r s : ℝ} {x : M} (h : Near r x) (e : r ≤ s) : Near s x :=
  h.imp fun _ d ↦ d.trans e

lemma of_mem {r : ℝ} (hr : 0 ≤ r) {x : M} (hx : x ∈ Set.range MF.ofWB) : Near r x := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨y, by simpa⟩

lemma add {r : ℝ} {x y : M} (hx : Near r x) (hy : Near r y) : Near r (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b, ?_⟩
  rw [map_add,add_sub_add_comm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)

lemma sum {r : ℝ} (hr : 0 ≤ r) {ι : Type} {x : ι → M} (hx : ∀ i, Near r (x i))
    (s : Finset ι) : Near r (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa⟩
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact add (hx i) ih

lemma move {r : ℝ} {x y : M} (h : ‖x-y‖ ≤ r) (hy : Near r y) : Near r x := by
  rw [← sub_add_cancel x y]
  exact add ⟨0, by simpa⟩ hy

lemma scale {r s : ℝ} {x y : M} (h : Near r x)
    (hy : y ∈ Set.range MF.ofWB) (le : ‖y‖ ≤ s) : Near (s*r) (y*x) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,rfl⟩ := hy
  refine ⟨b*a, ?_⟩
  rw [map_mul, ← mul_sub]
  exact (norm_mul_le ..).trans
    (mul_le_mul le ha (norm_nonneg _) ((norm_nonneg _).trans le))

lemma frob {r : ℝ} {x : M} (hx : Near r x) : Near (r^p) (MF.frob x) := by
  obtain ⟨a,h⟩ := hx
  refine ⟨WB.frob a, ?_⟩
  rw [← MF.frob_ofWB, ← map_sub, MF.norm_frob]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma mem [CompleteSpace K] {x : M} (h : ∀ r > 0, Near r x) :
    x ∈ Set.range MF.ofWB := by
  apply MF.isometry_ofWB.isClosedEmbedding.isClosed_range.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r,pos,lt⟩ := exists_between hε
  obtain ⟨y,d⟩ := h r pos
  exact ⟨_, ⟨y,rfl⟩, (dist_eq_norm ..).trans_lt (d.trans_lt lt)⟩

/-- Approximate if and only if the negative digits are small.
Reverse as in Hiss (`remove`). -/
private lemma digit_iff (x : Bounded p K) {r : ℝ} (hr : 0 ≤ r) :
    Near r (MF.ofBounded x) ↔ ∀ i < 0, ‖x.digit i‖ ≤ r := by
  constructor
  · rintro ⟨y,h⟩ i hi
    rw [MF.ofWB_eq, ← map_sub, MF.norm_ofBounded, Bounded.norm_le] at h
    let d := x - WB.toBounded y
    have he : (x - d).toLaurent.Fil 0 := by
      rw [show x-d = WB.toBounded y from sub_sub_cancel ..]
      exact (WB.exists_toBounded _).mp ⟨_,rfl⟩
    rw [map_sub,Laurent.fil_sub_iff] at he
    rw [show x.digit i = d.digit i from he i hi]
    exact h i
  · intro h
    let f i := if i < 0 then x.digit i else 0
    have hf i : ‖f i‖ ≤ r := by unfold f; split; exact h _ ‹_›; simpa
    obtain ⟨b,hb⟩ := x.eventually_digit_zero
    obtain ⟨d,hd⟩ := Bounded.exists_digit (p := p) f
      ⟨b,fun i hi ↦ by simp [f,hb _ hi]⟩ ⟨_,hf⟩
    have he : (x - d).toLaurent.Fil 0 := by
      rw [map_sub,Laurent.fil_sub_iff]
      exact fun i hi ↦ ((hd i).trans (ite_eq_left hi)).symm
    obtain ⟨y,hy⟩ := (WB.exists_toBounded _).mpr he
    refine ⟨y,?_⟩
    rw [MF.ofWB_eq,hy, ← map_sub,sub_sub_cancel,MF.norm_ofBounded,Bounded.norm_le]
    intro i
    rw [hd]
    exact hf i

variable [CompleteSpace K] [IsAlgClosed K]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

local notation "N" => MF p (Ban K A)
local notation "Z" => A →ₐ[K] K

omit [IsAlgClosed K] [Nontrivial A] in
private lemma ban (u : Ban K A) {r s : ℝ} (hr : 0 < r) (lt : r < s) :
    Divides Berk.pt (fun z ↦ ‖Ban.eval z u‖ ≤ r) (fun z ↦ ‖Ban.eval z u‖ ≤ s) := by
  obtain ⟨n,a,g,h⟩ := u.approx r hr
  have hp : 0 < ringExpChar K ^ n := pow_pos (expChar_pos K _) _
  have test (z : Z) {t} (le : r ≤ t) :
      ‖Ban.eval z u‖ ≤ t ↔ Berk.pt z a ≤ t^(ringExpChar K ^ n) := by
    change _ ↔ ‖z a‖ ≤ _
    rw [← (h z).1, norm_pow, pow_le_pow_iff_left₀ (norm_nonneg _) (hr.le.trans le) hp.ne',
      ← dist_zero_right, ← dist_zero_right]
    have hi := (h z).2.trans le
    exact ⟨fun e ↦ (IsUltrametricDist.dist_triangle_max ..).trans
      (max_le ((dist_comm ..).trans_le hi) e),
      fun e ↦ (IsUltrametricDist.dist_triangle_max ..).trans (max_le hi e)⟩
  refine Divides.test (Berk.continuous_eval a) (pow_lt_pow_left₀ lt hr.le hp.ne')
    (fun z ↦ (test z le_rfl).mp) ?_
  exact fun z hn ↦ le_of_not_ge (mt (test z lt.le).mpr hn)

lemma divides (x : N) {r s : ℝ} (hr : 0 < r) (lt : r < s) :
    Divides Berk.pt (fun z ↦ Near r (merEval p z x)) (fun z ↦ Near s (merEval p z x)) := by
  obtain ⟨a,ha⟩ := MF.denseRange_ofBounded.exists_dist_lt x hr
  rw [dist_eq_norm] at ha
  let b (z : Z) := Bounded.map p (Ban.eval z).toRingHom (Ban.norm_eval_le z) a
  have hb z : ‖merEval p z x - MF.ofBounded (b z)‖ ≤ r := by
    unfold b merEval
    rw [← MF.map_ofBounded, ← map_sub]
    exact (MF.norm_map_le ..).trans ha.le
  obtain ⟨d,hd⟩ := a.eventually_digit_zero
  refine (Divides.all fun i : Set.Ico d 0 ↦ ban (a.digit i) hr lt).adjust ?_ ?_
  · intro z h i
    have hn : Near r (MF.ofBounded (b z)) := move ((norm_sub_rev ..).trans_le (hb z)) h
    have hi := (digit_iff _ hr.le).mp hn i i.2.2
    unfold b at hi
    rw [Bounded.digit_map] at hi
    exact hi
  · intro z h
    apply move ((hb z).trans lt.le)
    rw [digit_iff _ (hr.trans lt).le]
    intro i hi
    rcases lt_or_ge i d with ilt|ile
    · simp [b,hd i ilt,(hr.trans lt).le]
    · unfold b
      rw [Bounded.digit_map]
      exact h ⟨i,ile,hi⟩

end Near
end OAI.NumberTheory.Langlands.LatticeModifications.Haunt
