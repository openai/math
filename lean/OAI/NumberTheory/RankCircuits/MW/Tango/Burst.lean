module
public import OAI.NumberTheory.RankCircuits.MW.Tango.Chip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Tango

open scoped OAI.NumberTheory.RankCircuits.Tally
open Finset Axis

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι}
  {X : Type*} [PseudoMetricSpace X]

/-- Rooted bracket. -/
def br (y x z : X) : ℝ :=
  (dist y x ^ 2 + dist y z ^ 2 - dist x z ^ 2) / 2

lemma br_comm (y x z : X) : br y x z = br y z x := by
  unfold br
  rw [dist_comm x z]
  cash

lemma br_self (y x : X) : br y y x = 0 := by
  unfold br; rw [dist_self]; cash

lemma br_bound (y x z : X) : |br y x z| ≤ dist y x * dist y z := by
  have t := dist_triangle x y z
  have u := dist_triangle y z x
  rw [dist_comm x y] at t
  rw [dist_comm z x] at u
  cash [dist_triangle y x z, show 0 ≤ dist x z from dist_nonneg] unfold [br]

/-- Pair term in BG. -/
def Qpair (y : X) {I : Type} [Fintype I] (w : I → ℝ)
    (z : I → ι → ℝ) (F : I → X) : ℝ :=
  (∑ i, ∑ j, w i * w j * mass (z i - z j) * br y (F i) (F j)) / 2

/-- Mixed term in BG. -/
def Lmix (y x : X) (A B : ℝ) {I : Type} [Fintype I] (w : I → ℝ)
    (z : I → ι → ℝ) (F : I → X) : ℝ :=
  ∑ i, w i * (A * mass (z i) + B) * br y (F i) x

/-- BG inequality, for charge doublets (opposite charges), with mirror
flags at the root. Epigraph form; `Ready` expresses admissible test
price (for the shifted mark at z), `Price` the base height bound, `Energy`
the energy bound. -/
def Doublet (y : X) (Ready : (ι → ℝ) → X → ℝ → Prop)
    (Price Energy : X → ℝ → Prop) : Prop :=
  ∀ {I : Type} [Fintype I] (w : I → ℝ) (z : I → ι → ℝ)
    (F : I → X) (h p : I → ℝ) (m A B : ℝ),
    (∀ i, Ready (z i) (F i) (h i)) → (∀ i, Ready (-z i) y (p i)) →
    (∀ i, 0 ≤ w i) → 0 < m →
    A = 2 * ∑ i, w i → B = 2 * ∑ i, w i * mass (z i) → 0 < A → 0 < B →
    ∃ x H J, Price x H ∧ Energy x J ∧
      m * (A*H + B*J) + A*B*dist y x ^ 2 - Lmix y x A B w z F +
        Qpair y w z F ≤ m * ∑ i, w i * (h i + p i)

/-- Lower bound in Moreau-envelope form. -/
def Supports (τ k : ℝ) (y step : X) (Price : X → ℝ → Prop) : Prop :=
  ∀ x h, Price x h → br y step x - dist y x ^ 2 / 2 ≤ τ*(h-k)

namespace Burst

def cons {I α : Type*} (a0 : α) (f : I → α) : Option I → α
  | none => a0
  | some i => f i

private lemma pair_cons (y : X) {I : Type} [Fintype I] (w : I → ℝ)
    (z : I → ι → ℝ) (F : I → X) (q : ℝ) (u : ι → ℝ) (x : X) :
    Qpair y (cons q w) (cons u z) (cons x F) =
    Qpair y w z F + q * ∑ i, w i * mass (z i - u) * br y (F i) x := by
  unfold Qpair
  simp only [Fintype.sum_option, cons, sub_self, mass_zero, mul_zero, zero_mul, zero_add]
  focus_sum
  intro i
  rw [mass_comm u, br_comm y x]
  cash

variable {y : X} {U : Axis K → Bool → X} {δ C τ : ℝ} {n : ι}

/-- Local geometry and parameter assumptions. -/
structure Setup (n : ι) (y : X) (U : Axis K → Bool → X) (δ C τ : ℝ) : Prop where
  hn : n ∉ K
  hδ : 0 < δ
  hδ' : δ ≤ 1/4
  ht : 0 < τ
  ht' : τ ≤ δ^4
  hC : 64 + 16*K.card ≤ C
  length : ∀ v s, dist y (U v s) ≤ C*τ
  opp : ∀ x v, br y (U v true) x + br y (U v false) x ≤ 0
  gramBound : ∀ v s v' s',
    τ^2 * sign s * sign s' * gram v v' - C*τ^3 ≤ br y (U v s) (U v' s')

variable (S : Setup n y U δ C τ)
include S

private lemma weights :
    4 ≤ ∑ i : Chip K, β δ i ∧ (∑ i : Chip K, β δ i) ≤ C / 8 := by
  rw [β_sum]
  constructor <;> cash [S.hδ, S.hδ', S.hC]

private lemma quad :
    -(C^3 * τ^3) ≤
    Qpair y (β δ) (locus n δ) (fun i => U (dir i) (side i)) := by
  have he := fun i => mass_locus S.hn S.hδ.le S.hδ' i
  have ht : 0 ≤ C*τ^3 := by cash [S.hC, S.ht]
  unfold Qpair
  apply (le_div_iff₀ (by cash : (0 : ℝ) < 2)).2
  calc
    _ ≤ - ((∑ i : Chip K, β δ i) * (∑ i : Chip K, β δ i) * (8 * (C*τ^3))) +
        τ^2 * ∑ p : Chip K, ∑ q : Chip K,
          β δ p * β δ q * mass (locus n δ p - locus n δ q) *
            sign (side p) * sign (side q) * gram (dir p) (dir q) := by
      rw [sum_pair S.hn]
      cash [weights S, C^2 - 64*(∑ i : Chip K, β δ i)^2]
    _ ≤ _ := by
      focus_sum; intro p; focus_sum; intro q
      have hm : 0 ≤ mass (locus n δ p - locus n δ q) ∧
          mass (locus n δ p - locus n δ q) ≤ 8 := by
        refine ⟨mass_nonneg _, ?_⟩
        cash only [mass_sub_le (locus n δ p) (locus n δ q), he p, he q]
      cash only [hm, β_nn S.hδ.le p, β_nn S.hδ.le q, ht, β δ p * β δ q * (C*τ^3),
        S.gramBound (dir p) (side p) (dir q) (side q)]

private lemma pair (F : X) {q : ℝ} (hq : 0 ≤ q) :
    -(C^3 * τ^3) +
      q * (4*δ * br y (U g true) F - C * δ^2 * (C*τ*dist y F)) ≤
    Qpair y (cons q (β δ)) (cons (unit n) (locus n δ))
      (cons F fun i => U (dir i) (side i)) := by
  rw [pair_cons]
  refine add_le_add (quad S) (mul_le_mul_of_nonneg_left ?_ hq)
  have hd : 0 ≤ dist y F := dist_nonneg
  have hd' : 0 ≤ C*τ*dist y F := by cash [S.hC, S.ht]
  refine le_trans ?_ (sum_test S.hδ.le hd' (fun v s => br y (U v s) F) ?_)
  · cash [weights S, δ^2 * (C*τ*dist y F)]
  intro v s
  cash [S.length v s, br_bound y (U v s) F]

private lemma mix (x F : X) {q A B : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Lmix y x A B (cons q (β δ)) (cons (unit n) (locus n δ))
      (cons F fun i => U (dir i) (side i)) ≤
    q * (A+B) * (dist y x * dist y F) +
    4*δ*(A * br y (U a true) x + B * br y (U b true) x) := by
  unfold Lmix
  rw [Fintype.sum_option]
  simp only [cons, mass_unit, mul_one]
  refine add_le_add ?_ (sum_dir S.hn S.hδ.le A B ha hb
    (fun v s => br y (U v s) x) (S.opp x))
  cash [br_bound y F x]

private lemma bounds {q A B : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ea : A = 2 * ∑ i : Option (Chip K), cons q (β δ) i)
    (eb : B = 2 * ∑ i : Option (Chip K),
      cons q (β δ) i * mass (cons (unit n) (locus n δ) i)) :
    (4 ≤ A ∧ A ≤ C) ∧ (4 ≤ B ∧ B ≤ C) := by
  have lo : A/2 ≤ B := by
    rw [ea, eb]
    focus_sum
    rintro (_|i)
    · rw [cons, cons, mass_unit]; cash only [hq]
    simp only [cons]
    cash only [β_nn S.hδ.le i, mass_locus S.hn S.hδ.le S.hδ' i]
  have hi : B ≤ 2*A := by
    rw [ea, eb]
    focus_sum
    rintro (_|i)
    · rw [cons, cons, mass_unit]; cash only [hq]
    simp only [cons]
    cash only [β_nn S.hδ.le i, mass_locus S.hn S.hδ.le S.hδ' i]
  rw [Fintype.sum_option] at ea
  simp only [cons] at ea
  constructor <;> constructor <;> cash [weights S]

omit S in
private lemma finish {A B D x k H J ra rb r Q L h q V : ℝ}
    (ha : 4 ≤ A ∧ A ≤ C) (hb : 4 ≤ B ∧ B ≤ C)
    (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (ht : 0 < τ) (ht' : τ ≤ δ^4)
    (hx : 0 ≤ x) (hD : 0 ≤ D) (eq : q = 4*δ*τ*δ) (hq : 0 < q)
    (p : ra - x^2/2 ≤ τ*(H-k)) (e : rb - x^2/2 ≤ τ*(J-1))
    (mix : L ≤ q * (A+B) * (x * D) + 4*δ*(A*ra + B*rb))
    (pair : -(C^3 * τ^3) + q*(4*δ*r - C*δ^2*(C*τ*D)) ≤ Q)
    (work : V = A*k + B + A*(C*τ^2) + q*(h-k-1-C*τ^2))
    (bg : 4*δ*τ * (A*H + B*J) + A*B*x^2 - L + Q ≤ 4*δ*τ * V) :
    r - C^4*δ*τ*(1+D^2) ≤ τ*(h-(k+1)) := by
  have core :
      4*δ*τ * (A*k + B) - (q*C*D)^2 ≤
      4*δ*τ * (A*H + B*J) + A*B*x^2 - L := by
    have m1 : A+B ≤ A*B := by cash only [ha,hb]
    have m2 : q * (A+B) * (x*D) ≤ x^2 + (q*C*D)^2 := by
      cash only [hx,hD,hq,ha,hb,x-q*C*D,q*(x*D)]
    cash only [p,e,mix,m1,m2,hd,hd',ha,hb,4*δ*A,4*δ*B,
      (A+B)*x^2]
  let err := q*(4*δ)*(C^3*δ*τ)*(1+D^2)
  have v1 : (q*C*D)^2 ≤ err := by
    dsimp [err]; rw [eq]
    cash only [ha,hd,ht,C^3-C^2,δ^4*τ^2,C^3*(1+D^2)-C^2*D^2]
  have v2 : C^3*τ^3 ≤ err := by
    dsimp [err]; rw [eq]
    cash only [ha,hd,ht,ht',C^3*τ^2]
  have v3 : q*(C*δ^2*(C*τ*D)) ≤ err := by
    cash only [hq,hd,ht,ha,1+D^2-D,D-1,C^3*(1+D^2)-C^2*D,q*δ^2*τ]
  have v4 : 4*δ*τ * (A*(C*τ^2)) ≤ err := by
    refine le_trans ?_ v2
    cash only [hd,hd',ha,ht,A*C, C^3 - 4*δ*A*C]
  have ve : err*4 ≤ q*(4*δ)*(C^4*δ*τ*(1+D^2)) := by
    cash only [ha,hd,ht,hq]
  have vn : 0 ≤ 4*δ*τ*q*(C*τ^2) := by cash only [hq,hd,ht,ha]
  apply le_of_mul_le_mul_left _ (by cash only [hq,hd] : 0 < q*(4*δ))
  rw [work] at bg
  cash (expand := 32) (tier := 0) -zeta only [core,pair,bg,v1,v2,v3,v4,ve,vn]

/-- Local tangent induction (one point).

From support for the marked height with K marks and for the energy
of the next axis, and sharp price upper bounds near a root, the burst
of chipped probes forces approximate tangent support for the shifted
height (adding the next unit mark).

`τ` is a single small step as in `Setup`. `Ready` will only be required on
a coefficient ring; we restrict membership here to squared-norm ≤ 2. -/
theorem burst {Price Energy : X → ℝ → Prop}
    {Ready : (ι → ℝ) → X → ℝ → Prop}
    (bg : Doublet y Ready Price Energy)
    (old : Supports τ K.card y (U a true) Price)
    (energy : Supports τ 1 y (U b true) Energy)
    (R : Subring ℝ) (hδ : δ ∈ R)
    (chip : ∀ z : ι → ℝ, (∀ j, z j ∈ R) → mass z ≤ 2 →
      ∀ v s, Ready z (U v s)
        (K.card + mass z + τ*sign s*force z v + C*τ^2))
    (mirror : ∀ z : ι → ℝ, (∀ j, z j ∈ R) → mass z ≤ 2 →
      Ready z y (K.card + mass z + C*τ^2))
    {F : X} {h : ℝ} (test : Ready (unit n) F h) :
    br y (U g true) F - C^4*δ*τ*(1+dist y F ^ 2) ≤ τ*(h-(K.card+1)) := by
  let m := 4*δ*τ
  let q := m*δ
  have hm : 0 < m := by cash only [S.hδ,S.ht]
  have hq : 0 < q := by cash only [S.hδ,hm]
  have hq' : q ≤ 1 := by cash only [S.hδ,S.hδ',S.ht,S.ht',1-δ^2,1-δ^4]
  let w := cons q (β (K := K) δ)
  let z := cons (unit n) (locus (K := K) n δ)
  let points := cons F (fun i : Chip K => U (dir i) (side i))
  let A := 2 * ∑ i, w i
  let B := 2 * ∑ i, w i * mass (z i)
  obtain ⟨ha,hb⟩ := bounds S (A := A) (B := B) hq.le hq' rfl rfl
  have ha' : 0 < A := by cash -zeta only [ha]
  have hb' : 0 < B := by cash -zeta only [hb]
  let hi := cons h fun i : Chip K => K.card + mass (locus n δ i) +
    τ * sign (side i) * force (locus n δ i) (dir i) + C*τ^2
  let p i := K.card + mass (z i) + C*τ^2
  have hz i : (∀ j, z i j ∈ R) ∧ mass (z i) ≤ 2 := by
    cases i with
    | none =>
      change (∀ j, unit n j ∈ R) ∧ mass (unit n) ≤ 2
      rw [mass_unit]
      refine ⟨fun j => ?_, by cash only⟩
      rw [unit, Pi.single_apply]
      split; exact R.one_mem; exact R.zero_mem
    | some i =>
      exact ⟨locus_in R hδ i, (mass_locus S.hn S.hδ.le S.hδ' i).2⟩
  have hready i : Ready (z i) (points i) (hi i) := by
    cases i with
    | none => exact test
    | some i =>
      exact chip (z (some i)) (hz _).1 (hz _).2 (dir i) (side i)
  have hmirror i : Ready (-z i) y (p i) := by
    unfold p
    rw [← mass_neg]
    refine mirror _ (fun j => R.neg_mem ((hz i).1 j)) ?_
    rw [mass_neg]; exact (hz i).2
  have hw : ∀ i, 0 ≤ w i := by
    rintro (_|i)
    · exact hq.le
    exact β_nn S.hδ.le _
  obtain ⟨x,H,J,hH,hJ,hbg⟩ :=
    bg w z points hi p m A B hready hmirror hw hm rfl rfl ha' hb'
  refine finish ha hb S.hδ S.hδ' S.ht S.ht' dist_nonneg dist_nonneg rfl hq
    (old x H hH) (energy x J hJ) (mix S x F hq.le ha'.le hb'.le)
    (pair S F hq.le) ?_ hbg
  have work := sum_force (δ := δ) S.hn
  unfold A B w p z hi
  rw [Fintype.sum_option,
    Fintype.sum_option (f := cons q (β δ)),
    Fintype.sum_option (f := fun i => cons q (β δ) i * mass _)]
  simp only [cons, mass_unit]
  atom_sum at work ⊢
  cash only [work]

end Burst
end OAI.NumberTheory.RankCircuits.MW.Tango
