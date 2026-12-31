module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Shell

/-!
# Local branching by linear stars

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope

open Set Filter Topology

variable {α X Y K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {P : Pit α X Y} {p : Y → ℝ} {W : P.Window K} {d : α → ℝ}

/-- A depth d with clearance 2t from all the faces. -/
def Space (W : P.Window K) (d : α → ℝ) (t : ℝ) : Prop :=
  ∀ i, W.lo i + 2*t < d i ∧ d i + 2*t < W.hi i

omit [IsUltrametricDist K] in
lemma space [Fintype α] (hd : d ∈ W.band) : ∀ᶠ t in 𝓝[>] 0, Space W d t := by
  refine eventually_all.mpr fun i => ?_
  have c (x : ℝ) : Tendsto (fun t => x + 2*t) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous (fun t => x + 2*t) := by fun_prop
    simpa [ContinuousWithinAt] using this.continuousWithinAt (x := 0) (s := Ioi 0)
  exact ((c _).eventually (gt_mem_nhds (hd i).1)).and
    ((c _).eventually (gt_mem_nhds (hd i).2))

def Bits (v : α → ℝ) : Prop := ∀ i, v i = 0 ∨ v i = 1

lemma bits_one : Bits (1 : α → ℝ) := fun _ => .inr rfl

lemma bits_single [DecidableEq α] (i : α) : Bits (Pi.single i 1 : α → ℝ) := by
  intro j
  by_cases e : j = i
  · exact .inr (by simp [e])
  · exact .inl (Pi.single_eq_of_ne e _)

variable {ι : Type} {t : ℝ} {v : α → ℝ} {w : ι → α → ℝ}

omit [IsUltrametricDist K] in
lemma Space.incoming (h : Space W d t) (ht : 0 < t) (hv : Bits v) :
    d - t • v ∈ W.band := by
  intro i
  rcases hv i with e|e <;> simp [e] <;> constructor <;> linarith [h i]

omit [IsUltrametricDist K] in
lemma Space.outgoing (h : Space W d t) (ht : 0 < t) (hv : Bits v) :
    d + t • v ∈ W.band := by
  intro i
  rcases hv i with e|e <;> simp [e] <;> constructor <;> linarith [h i]

structure Spokes (W : P.Window K) (d v : α → ℝ) (w : ι → α → ℝ)
    (digits : α → K) (target : ι → α → K) where
  b : α → K
  hole : ι → K
  small (i) : ‖b i‖ ≤ W.r d i
  still (i) : v i = 0 → b i = 0
  one (j) : ‖hole j‖ = 1
  sep : Pairwise fun j k => ‖hole j - hole k‖ = 1
  hit (j i) : w j i = 1 → digits i + b i * hole j = target j i

namespace Spokes

variable {target : ι → α → K} {digits : α → K} (S : Spokes W d v w digits target)

def δ (z : K) (i : α) := S.b i * z

def star (ht : Strict K t) : Star K ι where
  t := t
  pos := ht.pos
  strict := ht.valued
  hole := S.hole
  inside j := (S.one j).le
  sep := S.sep
  o := 0
  center := by simp
  away := by simp [S.one]

omit [IsUltrametricDist K] in
lemma safe (ht : Strict K t) (hs : Space W d t) : (S.star ht).Safe S.δ where
  shape := .inl ⟨_, fun _ _ => rfl⟩
  van := by ext; simp [δ, star]
  small z hz i := by
    rw [δ, norm_mul]
    refine (mul_le_mul (S.small i) (show ‖z‖ ≤ Real.exp (2*t) from hz.1)
      (norm_nonneg _) (W.r_pos d i).le).trans ?_
    rw [Pit.Window.r, ← Real.exp_add, Real.exp_le_one_iff]
    linarith [hs i]

lemma outer (ht : 0 < t) (hv : Bits v) {z : K} (hz : ‖z‖ = Real.exp t)
    {i : α} {a : K} (ha : ‖digits i - a‖ ≤ W.r d i) :
    ‖digits i + S.δ z i - a‖ ≤ W.r (d - t • v) i := by
  have le : (d - t • v) i ≤ d i := by
    rcases hv i with e|e <;> simp [e, ht.le]
  rw [add_sub_right_comm]
  refine uadd (ha.trans (W.r_le le)) ?_
  rcases hv i with e|e
  · simpa [δ, S.still i e] using (W.r_pos (d - t • v) i).le
  · have h : d i - (d - t • v) i = t := by simp [e]
    rw [δ, norm_mul, hz, ← W.r_eq h]
    exact mul_le_mul_of_nonneg_right (S.small i) (Real.exp_pos _).le

lemma inner (ht : 0 < t) {j} (hw : Bits (w j)) {z}
    (hz : ‖z - S.hole j‖ = Real.exp (-t)) {i}
    (ha : ‖digits i - target j i‖ ≤ W.r d i) :
    ‖digits i + S.δ z i - target j i‖ ≤ W.r (d + t • w j) i := by
  rcases hw i with e|e
  · have h : (d + t • w j) i ≤ d i := by simp [e]
    rw [add_sub_right_comm]
    refine (uadd ha ?_).trans (W.r_le h)
    have hz' := ueq (hz.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))) (S.one j)
    rw [δ, norm_mul, hz', mul_one]
    exact S.small i
  · have h : d i - (d + t • w j) i = -t := by simp [e]
    rw [← S.hit j i e, δ, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hz, ← W.r_eq h]
    exact mul_le_mul_of_nonneg_right (S.small i) (Real.exp_pos _).le

end Spokes

variable [Fintype α] [Fintype ι] [IsAlgClosed K]

lemma fan (hp : P.Regular K p) (comp : W.Compared p) (full : W.Full)
    (hd : d ∈ W.band) (ht : Strict K t) (hs : Space W d t)
    (hv : Bits v) (hw : ∀ j, Bits (w j))
    {x a} (hx : W.Roots x a) (ha : ∀ i, ‖a i‖ ≤ 1) {x' : ι → X}
    {target : ι → α → K} (hx' : ∀ j, W.Roots (x' j) (target j))
    (ha' : ∀ j i, ‖target j i - a i‖ ≤ W.r d i)
    {c : α → K} (hc : ∀ i, ‖c i - a i‖ ≤ W.r d i)
    (spokes : ∀ g : α → K, (∀ i, ‖g i - c i‖ < W.r d i) →
      Nonempty (Spokes W d v w g target)) :
    P.value p x (d - t • v) + ∑ j, P.value p (x' j) (d + t • w j) ≤
      (1 + Fintype.card ι : ℝ) * P.value p x d := by
  have hc' i : ‖c i‖ ≤ 1 := by
    simpa using uadd ((hc i).trans (W.r_small hd i)) (ha i)
  by_contra! bad
  have pos : 0 < 1 + (Fintype.card ι : ℝ) := by positivity
  obtain ⟨y, hy, gen, low⟩ := near hp full hx hd hc' hc ((lt_div_iff₀' pos).mpr bad)
  obtain ⟨S⟩ := spokes _ gen
  have hval := (lt_div_iff₀' pos).mp low
  have digit i := utrans (gen i).le (hc i)
  refine hval.not_ge (comp y hy (S.star ht) S.δ (S.safe ht hs) _ _ ?_ ?_)
  · intro z hz
    exact hx.step hp.bdd (hs.incoming ht.pos hv)
      (fun i => S.outer ht.pos hv hz (digit i))
  · intro j z hz
    exact (hx' j).step hp.bdd (hs.outgoing ht.pos (hw j))
      (fun i => S.inner ht.pos (hw j) hz
        (utrans (digit i) (by rw [norm_sub_rev]; exact ha' j i)))

end OAI.NumberTheory.Langlands.LatticeModifications.Slope
