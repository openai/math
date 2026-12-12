module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Test

/-!
# Barycentric subdivision on tuples; acyclicity of locally zero cochains

We want the standard subdivision argument on cochains to prove
that the subcomplex of locally zero cochains is acyclic. To this
end we use the barycentric subdivision operator on tuple cochains
of sets equipped with a barycenter operation. For tuples of rational
points of a simplex the operator is nilpotent on any cochain which
is zero on all sufficiently small tuples. Thus summing homotopies
gives a solution to `d b = c`, natural under restriction to subsimplices.
This lets us pass to test cochains, by pulling back
to each simplex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti.Subdivision

variable {P Q A : Type} [AddCommGroup A] {m n : ℕ}

/-- Tuple cochains, indexed by tuple length rather than simplicial degree
(including the empty tuple). -/
abbrev Co (P A : Type) (n : ℕ) := (Fin n → P) → A

def d : Co P A n →+ Co P A (n+1) where
  toFun c v := altSum fun i => c (v ∘ i.succAbove)
  map_zero' := funext fun _ => altSum_zero
  map_add' _ _ := funext fun _ => altSum_add _ _

theorem d_apply (c : Co P A n) (v) :
    d c v = altSum (fun i => c (v ∘ i.succAbove)) := rfl

theorem d_d (c : Co P A n) : d (d c) = 0 := by
  funext v
  simp only [d_apply]
  apply altSum_altSum
  intro i j h
  refine congrArg c (funext fun k => congrArg v ?_)
  rw [← Fin.succAbove_succAbove_succAbove_predAbove,
    Fin.succAbove_castSucc_of_le _ _ h, Fin.predAbove_castSucc_of_le _ _ h]

def cone (x : P) : Co P A (n+1) →+ Co P A n where
  toFun c v := c (Fin.cons x v)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cone_d (x : P) (c : Co P A (n+1)) :
    cone x (d c) = c - d (cone x c) := by
  funext v
  change d c (Fin.cons x v) = c v - altSum (fun i =>
    c (Fin.cons x (v ∘ i.succAbove)))
  rw [d_apply, altSum_succ]
  congr 1
  · refine congrArg altSum (funext fun i => congrArg c (funext fun j => ?_))
    cases j using Fin.cases <;> simp [Fin.succ_succAbove_succ]

theorem cone_d_zero (x : P) (c : Co P A 0) : cone x (d c) = c := by
  funext v
  change d c (Fin.cons x v) = _
  rw [d_apply, altSum_succ, altSum_nil, sub_zero]
  exact congrArg c (Subsingleton.elim _ _)

def pull (f : P → Q) : Co Q A n →+ Co P A n where
  toFun c v := c (f ∘ v)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pull_apply (f : P → Q) (c : Co Q A n) (v) :
    pull f c v = c (f ∘ v) := rfl

theorem d_pull (f : P → Q) (c : Co Q A n) :
    d (pull f c) = pull f (d c) := rfl

theorem cone_pull (f : P → Q) (x : P) (c : Co Q A (n+1)) :
    cone x (pull f c) = pull f (cone (f x) c) :=
  funext fun _ => congrArg c (Fin.comp_cons ..)

abbrev Center (P : Type) := ∀ n : ℕ, (Fin (n+1) → P) → P

def Comm (b : Center P) (r : Center Q) (f : P → Q) : Prop :=
  ∀ n v, f (b n v) = r n (f ∘ v)

/-- Subdivision, defined by subdividing the boundary
and coning from the center. -/
def sd (b : Center P) : ∀ {n}, Co P A n →+ Co P A n
  | 0 => AddMonoidHom.id _
  | n+1 => {
    toFun c v := d (sd b (cone (b n v) c)) v
    map_zero' := by funext; simp
    map_add' := by intros; funext; simp }

theorem sd_apply (b : Center P) (c : Co P A (n+1)) (v) :
    sd b c v = d (sd b (cone (b n v) c)) v := by
  rw [sd]; rfl

theorem sd_zero (b : Center P) (c : Co P A 0) :
    sd b c = c := by rw [sd]; rfl

theorem sd_d (b : Center P) (c : Co P A n) :
    sd b (d c) = d (sd b c) := by
  induction n with
  | zero =>
    funext
    rw [sd_apply, cone_d_zero]
  | succ n ih =>
    funext
    rw [sd_apply, cone_d, map_sub, map_sub, ih, d_d, sub_zero]

variable {b : Center P} {r : Center Q} {f : P → Q}

theorem Comm.sd_pull (h : Comm b r f) (c : Co Q A n) :
    sd b (pull f c) = pull f (sd r c) := by
  induction n with
  | zero => rw [sd_zero, sd_zero]
  | succ n ih =>
    funext
    rw [sd_apply, cone_pull, ih, d_pull, pull_apply, pull_apply, h, sd_apply]

/-- Homotopy. Recursively let
`K = 1 - sd - d H` and define `H` at the next step by applying
`K` after coning. -/
def H (b : Center P) : ∀ {n}, Co P A (n+1) →+ Co P A n
  | 0 => 0
  | n+1 =>
    let k : Co P A (n+1) →+ Co P A (n+1) :=
      AddMonoidHom.id _ - sd b - d.comp (H b)
    { toFun := fun c v => k (cone (b n v) c) v
      map_zero' := by funext; simp
      map_add' := by intros; funext; simp }

def K (b : Center P) : Co P A (n+1) →+ Co P A (n+1) :=
  AddMonoidHom.id _ - sd b - d.comp (H b)

theorem K_apply (b : Center P) (c : Co P A (n+1)) :
    K b c = c - sd b c - d (H b c) := rfl

theorem H_zero (b : Center P) (c : Co P A 1) : H b c = 0 := by
  rw [H]; rfl

theorem H_apply (b : Center P) (c : Co P A (n+2)) (v) :
    H b c v = K b (cone (b n v) c) v := by rw [H]; rfl

private theorem H_d_aux (h : ∀ z : Co P A n, K b (d z) = 0)
    (c : Co P A (n+1)) :
    H b (d c) = K b c := by
  funext
  rw [H_apply, cone_d, map_sub, h, sub_zero]

theorem K_d (b : Center P) (c : Co P A n) :
    K b (d c) = 0 := by
  induction n with
  | zero => rw [K_apply, sd_d, sd_zero, H_zero, map_zero, sub_zero, sub_self]
  | succ n ih =>
    rw [K_apply, sd_d, H_d_aux ih, K_apply, map_sub, map_sub, d_d, sub_zero, sub_self]

theorem H_d (b : Center P) (c : Co P A (n+1)) :
    H b (d c) = c - sd b c - d (H b c) :=
  H_d_aux (K_d b) c

theorem d_H (b : Center P) (c : Co P A (n+1)) (hc : d c = 0) :
    d (H b c) = c - sd b c :=
  (sub_eq_zero.mp ((H_d b c).symm.trans (by rw [hc, map_zero]))).symm

theorem Comm.H_pull (h : Comm b r f) (c : Co Q A (n+1)) :
    H b (pull f c) = pull f (H r c) := by
  induction n with
  | zero => rw [H_zero, H_zero, map_zero]
  | succ n ih =>
    funext
    rw [pull_apply, H_apply, H_apply, cone_pull, K_apply, K_apply,
      h.sd_pull, ih, d_pull, h]
    rfl

/-! ### Natural primitive -/

def Nil (b : Center P) (c : Co P A n) : Prop := ∃ k : ℕ, (sd b)^[k] c = 0

def telescope (b : Center P) : ℕ → Co P A (n+1) → Co P A n
  | 0, _ => 0
  | k+1, c => H b c + telescope b k (sd b c)

theorem telescope_zero (b : Center P) (k : ℕ) :
    telescope (n := n) (A := A) b k 0 = 0 := by
  induction k <;> simp [telescope, *]

theorem d_telescope {k : ℕ} {c : Co P A (n+1)}
    (hc : d c = 0) (hk : (sd b)^[k] c = 0) :
    d (telescope b k c) = c := by
  induction k generalizing c with
  | zero =>
    rw [telescope, map_zero]
    exact hk.symm
  | succ k ih =>
    have hc' : d (sd b c) = 0 := by rw [← sd_d, hc, map_zero]
    rw [telescope, map_add, d_H _ _ hc, ih hc' hk, sub_add_cancel]

theorem telescope_eq {c : Co P A (n+1)} {k l : ℕ}
    (hk : (sd b)^[k] c = 0) (hl : (sd b)^[l] c = 0) :
    telescope b k c = telescope b l c := by
  induction k generalizing l c with
  | zero => rw [show c = 0 from hk, telescope_zero, telescope_zero]
  | succ k ih =>
    cases l with
    | zero => rw [show c = 0 from hl, telescope_zero, telescope_zero]
    | succ l => rw [telescope, telescope, ih (c := sd b c) (l := l) hk hl]

theorem Comm.sd_iterate_pull (h : Comm b r f) (k : ℕ) (c : Co Q A n) :
    (sd b)^[k] (pull f c) = pull f ((sd r)^[k] c) :=
  (Function.Semiconj.iterate_right (fun z => (h.sd_pull z).symm) k c).symm

theorem Comm.telescope_pull (h : Comm b r f) (k : ℕ) (c : Co Q A (n+1)) :
    telescope b k (pull f c) = pull f (telescope r k c) := by
  induction k generalizing c with
  | zero => simp [telescope]
  | succ k ih =>
    rw [telescope, h.H_pull, h.sd_pull, ih, ← map_add, telescope]

open Classical in
/-- For a cochain killed by some iterate of subdivision. -/
def primitive (b : Center P) (c : Co P A (n+1)) : Co P A n :=
  if h : Nil b c then telescope b h.choose c else 0

theorem primitive_eq {c : Co P A (n+1)} {k : ℕ} (hk : (sd b)^[k] c = 0) :
    primitive b c = telescope b k c := by
  have h : Nil b c := ⟨k, hk⟩
  rw [primitive, dite_eq_left h]
  exact telescope_eq h.choose_spec hk

theorem primitive_zero : primitive (n := n) (A := A) b 0 = 0 :=
  (primitive_eq (k := 0) rfl).trans (telescope_zero ..)

theorem d_primitive {c : Co P A (n+1)} (hc : d c = 0) (hn : Nil b c) :
    d (primitive b c) = c := by
  obtain ⟨_, hk⟩ := hn
  rw [primitive_eq hk, d_telescope hc hk]

theorem Comm.primitive_pull (h : Comm b r f) {c : Co Q A (n+1)} (hc : Nil r c) :
    primitive b (pull f c) = pull f (primitive r c) := by
  obtain ⟨k, hk⟩ := hc
  have hk' : (sd b)^[k] (pull f c) = 0 := by rw [h.sd_iterate_pull, hk, map_zero]
  rw [primitive_eq hk', primitive_eq hk, h.telescope_pull]

/-! ### Mesh -/

def shrink (N : ℕ) : ℝ := N / (N + 1 : ℝ)

theorem shrink_nonneg (N) : 0 ≤ shrink N := by unfold shrink; positivity

theorem shrink_lt_one (N) : shrink N < 1 :=
  (div_lt_one (by positivity : 0 < (N + 1 : ℝ))).mpr (lt_add_one _)

theorem shrink_mono : Monotone shrink := by
  intro i j h
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold shrink
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

section

variable [PseudoMetricSpace P]

def Mesh (v : Fin n → P) (D : ℝ) : Prop :=
  ∀ i j, dist (v i) (v j) ≤ D

/-- Fits inside any closed ball containing the tuple. -/
def Inside (v : Fin n → P) (x : P) : Prop :=
  ∀ p R, (∀ i, dist (v i) p ≤ R) → dist x p ≤ R

structure Contracts (b : Center P) : Prop where
  inside (n v) : Inside v (b n v)
  dist_le (n v) {D} : Mesh v D → ∀ i, dist (v i) (b n v) ≤ shrink n * D

theorem Contracts.sd_zero (hb : Contracts b) {v : Fin n → P}
    {D : ℝ} (hD : 0 ≤ D) (hv : Mesh v D) {N : ℕ} (hn : n ≤ N + 1) (c : Co P A n)
    (hc : ∀ w, Mesh w (shrink N * D) → (∀ j, Inside v (w j)) → c w = 0) :
    sd b c v = 0 := by
  induction n with
  | zero =>
    rw [Subdivision.sd_zero]
    exact hc v (fun i => i.elim0) (fun i => i.elim0)
  | succ n ih =>
    rw [sd_apply, d_apply]
    refine Eq.trans (congrArg altSum (funext fun i => ?_)) (altSum_zero (n := n+1))
    refine ih (fun _ _ => hv _ _) (by omega) _ (fun w hw hi => ?_)
    have hin (j) : Inside v (w j) :=
      fun p R h => hi j p R (fun _ => h _)
    have hdist (j) : dist (w j) (b n v) ≤ shrink N * D :=
      (hin j _ _ (hb.dist_le n v hv)).trans
        (mul_le_mul_of_nonneg_right (shrink_mono (by omega)) hD)
    refine hc (Fin.cons (b n v) w) ?_ ?_
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      · rw [dist_self]; exact mul_nonneg (shrink_nonneg _) hD
      · rw [dist_comm]; exact hdist _
      · exact hdist _
      · exact hw _ _
    · intro j
      cases j using Fin.cases
      · exact hb.inside n v
      · rw [Fin.cons_succ]; exact hin _

theorem Contracts.sd_iterate_zero (hb : Contracts b) {ε : ℝ}
    {c : Co P A n} (hc : ∀ v, Mesh v ε → c v = 0)
    (k : ℕ) {D : ℝ} (hD : 0 ≤ D) (hk : shrink n ^ k * D ≤ ε)
    (v) (hv : Mesh v D) :
    (sd b)^[k] c v = 0 := by
  induction k generalizing D v with
  | zero =>
    rw [pow_zero, one_mul] at hk
    exact hc v fun i j => (hv i j).trans hk
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [pow_succ, mul_assoc] at hk
    exact hb.sd_zero hD hv (Nat.le_succ n) _ fun w hw _ =>
      ih (mul_nonneg (shrink_nonneg _) hD) hk w hw

open Filter in
theorem Contracts.nil [BoundedSpace P] (hb : Contracts b)
    {ε : ℝ} (hε : 0 < ε) {c : Co P A n} (hc : ∀ v, Mesh v ε → c v = 0) :
    Nil b c := by
  have hp : Bornology.IsBounded (Set.univ : Set P) :=
    Bornology.isBounded_univ.mpr inferInstance
  obtain ⟨D, hd, hD⟩ := ((eventually_gt_atTop 0).and
    (Metric.isBounded_iff_eventually.mp hp)).exists
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hd) (shrink_lt_one n)
  exact ⟨k, funext fun v => hb.sd_iterate_zero hc k hd.le ((lt_div_iff₀ hd).mp hk).le v
    (fun _ _ => hD trivial trivial)⟩

end

/-! ### Rational points of simplices -/

theorem blend_dist_le_sum (v : Fin (n+1) → simplex m) (x : simplex n) (p) :
    dist (blend v x) p ≤ ∑ i, x.val i * dist (v i) p := by
  change dist (blend v x).val p.val ≤ _
  refine (dist_pi_le_iff (Finset.sum_nonneg fun i _ =>
    mul_nonneg (x.property.1 i) dist_nonneg)).mpr fun j => ?_
  have e : (blend v x).val j - p.val j =
      ∑ i, x.val i * ((v i).val j - p.val j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.property.2, one_mul,
      blend_coord]
  rw [Real.dist_eq, e]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (x.property.1 i), ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist _ _ j) (x.property.1 i)

theorem blend_inside (v : Fin (n+1) → simplex m) (x : simplex n) :
    Inside v (blend v x) := by
  intro p R h
  apply (blend_dist_le_sum ..).trans
  calc
    _ ≤ ∑ i, x.val i * R :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (x.property.1 i))
    _ = R := by rw [← Finset.sum_mul, x.property.2, one_mul]

def bary (n) : simplex n := BarycentricSimplex.barycenter

theorem bary_val (i : Fin (n+1)) : (bary n).val i = (n+1 : ℝ)⁻¹ := by
  change (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ = (n + 1 : ℝ)⁻¹
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]

theorem ratPt_bary : RatPt (bary n) :=
  fun i => ⟨(n+1 : ℚ)⁻¹, by simp [bary_val]⟩

theorem dist_bary_le {v : Fin (n+1) → simplex m} {D} (h : Mesh v D) (i) :
    dist (v i) (blend v (bary n)) ≤ shrink n * D := by
  rw [dist_comm]
  apply (blend_dist_le_sum ..).trans
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), dist_self, mul_zero, add_zero]
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (n + 1 : ℝ)⁻¹ * D :=
      Finset.sum_le_sum (fun j _ => by
        rw [← bary_val j]
        exact mul_le_mul_of_nonneg_left (h j i) ((bary n).property.1 j))
    _ = _ := by
      simp [Finset.card_erase_of_mem, shrink, div_eq_mul_inv, mul_assoc]

abbrev Point (m) := {x : simplex m // RatPt x}

def vertices : Fin (m+1) → Point m := fun i => ⟨_, ratPt_vertex i⟩

def mix (v : Fin (n+1) → Point m) : C(simplex n, simplex m) :=
  blend (fun i => (v i).val)

theorem ratPt_mix (v : Fin (n+1) → Point m) {x} (hx : RatPt x) :
    RatPt (mix v x) :=
  hx.blend (fun i => (v i).property)

def center : Center (Point m) := fun _ v => ⟨_, ratPt_mix v ratPt_bary⟩

theorem contracts_center : Contracts (center (m := m)) where
  inside n v p := blend_inside (fun i => (v i).val) (bary n) p.val
  dist_le _ v _ h := dist_bary_le (v := fun i => (v i).val) h

def subpoint (w : Fin (n+1) → Point m) (p : Point n) : Point m :=
  ⟨_, ratPt_mix w p.property⟩

theorem mix_vertices : mix (vertices (m := m)) = .id _ :=
  blend_id

theorem mix_comp {k} (w : Fin (n+1) → Point m) (v : Fin (k+1) → Point n) :
    (mix w).comp (mix v) = mix (subpoint w ∘ v) :=
  blend_comp _ _

theorem comm_subpoint (w : Fin (n+1) → Point m) :
    Comm center center (subpoint w) :=
  fun k v => Subtype.ext (DFunLike.congr_fun (mix_comp w v) (bary k))

theorem subpoint_vertices (w : Fin (n+1) → Point m) :
    subpoint w ∘ vertices = w :=
  funext fun _ => Subtype.ext (blend_vertex ..)

theorem mix_face (i : Fin (n+2)) :
    mix (vertices ∘ i.succAbove) = face i :=
  (simplexMap_eq_blend i.succAbove).symm

theorem mix_comp_face (v : Fin (n+2) → Point m) (i) :
    (mix v).comp (face i) = mix (v ∘ i.succAbove) :=
  blend_comp_face _ _

/-- Subdivision is nilpotent on cochains which vanish on all
sufficiently small simplices. -/
theorem nil_center (c : Co (Point m) A (n+1))
    (h : ∀ x : simplex m, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ v, (∀ y, mix v y ∈ U) → c v = 0) :
    Nil center c := by
  choose U ho hx hc using h
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine contracts_center.nil (half_pos hδ) (fun v hv => ?_)
  obtain ⟨x, hx⟩ := h (v 0).val trivial
  exact hc x v fun y => hx (Metric.mem_ball.mpr (lt_of_le_of_lt
    (blend_inside _ y _ _ (fun i => hv i 0)) (half_lt_self hδ)))

end OAI.NumberTheory.Transcendence.Betti.Subdivision

namespace OAI.NumberTheory.Transcendence.Betti.Test

open Simplicial

variable {X : Test} {A : Type} [AddCommGroup A] {m n k : ℕ} {i j : ℤ}

def LocallyZero (c : (X.cochain A).E i) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (res U).f i c = 0

theorem LocallyZero.degree_zero {c : (X.cochain A).E 0} (h : LocallyZero c) :
    c = 0 := by
  refine SS.ext 0 rfl (fun s => ?_)
  obtain ⟨U, -, hx, hu⟩ := h (X.eval s (vertex 0))
  exact (res_zero_iff 0 rfl c).mp hu s fun x => by
    have : Subsingleton (simplex 0) := inferInstanceAs (Subsingleton (barycentricSimplex (Fin 1)))
    rwa [Subsingleton.elim x (vertex 0)]

namespace Subdivides

open Subdivision

variable (h : X.Subdivides)

/-- Restrict a test simplex along an affine map with rational vertices. -/
def restrict (s : X.K _⦋m⦌) (v : Fin (n+1) → Point m) : X.K _⦋n⦌ :=
  OK.lift (show X.OK ((X.eval s).comp (mix v)) from
    h (X.ok_eval s) _ (fun i => (v i).property))

theorem eval_restrict (s : X.K _⦋m⦌) (v : Fin (n+1) → Point m) :
    X.eval (h.restrict s v) = (X.eval s).comp (mix v) :=
  OK.eval_lift _

private theorem ext_s {s t : X.K _⦋m⦌} (e : X.eval s = X.eval t) : s = t := X.inj m e

theorem restrict_vertices (s : X.K _⦋m⦌) :
    h.restrict s vertices = s := by
  apply ext_s
  rw [eval_restrict, mix_vertices]
  rfl

theorem restrict_restrict (s : X.K _⦋m⦌) (w : Fin (n+1) → Point m)
    (v : Fin (k+1) → Point n) :
    h.restrict (h.restrict s w) v = h.restrict s (subpoint w ∘ v) := by
  apply ext_s
  rw [eval_restrict, eval_restrict, eval_restrict,
    ContinuousMap.comp_assoc, mix_comp]

theorem δ_restrict (s : X.K _⦋m⦌) (v : Fin (n+2) → Point m) (i) :
    X.K.δ i (h.restrict s v) = h.restrict s (v ∘ i.succAbove) := by
  apply ext_s
  rw [eval_δ, eval_restrict, eval_restrict, ContinuousMap.comp_assoc, mix_comp_face]

theorem restrict_face (s : X.K _⦋n+1⦌) (i : Fin (n+2)) :
    h.restrict s (vertices ∘ i.succAbove) = X.K.δ i s := by
  rw [← h.δ_restrict, restrict_vertices]

/-- Pull back to a simplex, as a cochain on its rational points. -/
def tuple (c : (X.cochain A).E n) (s : X.K _⦋m⦌) : Co (Point m) A (n+1) :=
  fun v => SS.eval n rfl c (h.restrict s v)

theorem tuple_vertices (c : (X.cochain A).E n) (s : X.K _⦋n⦌) :
    h.tuple c s vertices = SS.eval n rfl c s :=
  congrArg _ (h.restrict_vertices s)

theorem tuple_restrict (c : (X.cochain A).E n) (s : X.K _⦋m⦌)
    (w : Fin (k+1) → Point m) :
    h.tuple c (h.restrict s w) = Subdivision.pull (subpoint w) (h.tuple c s) :=
  funext fun v => congrArg (SS.eval n rfl c) (h.restrict_restrict s w v)

theorem d_tuple (c : (X.cochain A).E n) (s : X.K _⦋m⦌) :
    d (h.tuple c s) = h.tuple (n := n+1) ((X.cochain A).d (show _ = ((n+1 : ℕ) : ℤ) from rfl) c) s := by
  funext v
  simp only [d_apply, tuple]
  rw [SS.eval_d]
  simp only [δ_restrict]

theorem nil_tuple {c : (X.cochain A).E n} (h0 : LocallyZero c)
    (s : X.K _⦋m⦌) :
    Nil center (h.tuple c s) := by
  refine nil_center _ fun x => ?_
  obtain ⟨U, ho, hx, hU⟩ := h0 (X.eval s x)
  refine ⟨_, ho.preimage (X.eval s).continuous, hx, fun v hv =>
    (res_zero_iff n rfl c).mp hU (h.restrict s v) fun y => ?_⟩
  rw [eval_restrict]
  exact hv y

def solve (c : (X.cochain A).E ((n+1 : ℕ) : ℤ)) : (X.cochain A).E n :=
  fun s => primitive center (h.tuple c s) vertices

theorem tuple_solve {c : (X.cochain A).E ((n+1 : ℕ) : ℤ)} (h0 : LocallyZero c)
    (s : X.K _⦋m⦌) :
    h.tuple (h.solve c) s = primitive center (h.tuple c s) := by
  funext v
  change primitive center (h.tuple c (h.restrict s v)) vertices = _
  rw [tuple_restrict, (comm_subpoint _).primitive_pull (h.nil_tuple h0 _),
    Subdivision.pull_apply, subpoint_vertices]

theorem d_solve {c : (X.cochain A).E ((n+1 : ℕ) : ℤ)} (h0 : LocallyZero c)
    (hc : (X.cochain A).Cycle c) :
    (X.cochain A).d (show (n : ℤ)+1 = ((n+1 : ℕ) : ℤ) from rfl) (h.solve c) = c := by
  refine SS.ext (n+1) rfl (fun s => ?_)
  have hc' : d (h.tuple c s) = 0 := by
    rw [d_tuple, hc.d_zero]
    rfl
  rw [← h.tuple_vertices, ← h.tuple_vertices c, ← d_tuple, h.tuple_solve h0,
    d_primitive hc' (h.nil_tuple h0 _)]

theorem solve_zero {c : (X.cochain A).E ((n+1 : ℕ) : ℤ)}
    (U : Set X) (hu : (res U).f _ c = 0) :
    (res U).f _ (h.solve c) = 0 := by
  refine (res_zero_iff n rfl _).mpr fun s hs => ?_
  have e : h.tuple c s = 0 := by
    funext v
    refine (res_zero_iff (n+1) rfl c).mp hu (h.restrict s v) (fun x => ?_)
    rw [eval_restrict]
    exact hs _
  change primitive center (h.tuple c s) vertices = _
  rw [e, primitive_zero]; rfl

include h

/-- Any locally zero cocycle has a primitive which vanishes on
every subset where the cocycle vanishes. -/
theorem exact (e : i+1 = j) (c : (X.cochain A).E j)
    (h0 : LocallyZero c) (hc : (X.cochain A).Cycle c) :
    ∃ b, (X.cochain A).d e b = c ∧
      ∀ U : Set X, (res U).f j c = 0 → (res U).f i b = 0 := by
  by_cases hj : 0 < j
  · lift i to ℕ using by omega
    obtain rfl : j = ((i+1 : ℕ) : ℤ) := by omega
    exact ⟨_, h.d_solve h0 hc, h.solve_zero⟩
  · have hz : c = 0 := by
      rcases (not_lt.mp hj).eq_or_lt with rfl | hj
      · exact h0.degree_zero
      · have := SS.isGE (K := X.K) (A := A) j hj
        exact Subsingleton.elim _ _
    exact ⟨0, (map_zero _).trans hz.symm, fun _ _ => map_zero _⟩

theorem acyclic (e : i+1 = j) (c : (X.cochain A).E j)
    (h0 : LocallyZero c) (hc : (X.cochain A).Cycle c) :
    ∃ b, (X.cochain A).d e b = c ∧ LocallyZero b := by
  obtain ⟨b, hb, hU⟩ := h.exact e c h0 hc
  refine ⟨b, hb, fun x => ?_⟩
  obtain ⟨U, ho, hx, hu⟩ := h0 x
  exact ⟨U, ho, hx, hU U hu⟩

open Cx in
/-- Modding out by locally zero cochains does not change cohomology. -/
theorem qiso {Y : Cx} (f : X.cochain A ⟶ₖ Y)
    (hs : ∀ k, Function.Surjective (f.f k))
    (hz : ∀ k c, f.f k c = 0 ↔ LocallyZero c) :
    f.Qiso := by
  intro k
  refine ⟨(f.H_inj_iff k).mpr ?_, (f.H_surj_iff k).mpr ?_⟩
  · rintro c hc ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := hs _ y
    obtain ⟨b, hb, -⟩ := h.acyclic (sub_add_cancel k 1)
      (c - (X.cochain A).d (sub_add_cancel k 1) a)
      ((hz k _).mp (by rw [map_sub, ← f.comm, hy, sub_self]))
      (hc.sub (cycle_d ..))
    exact ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

  · intro y hy
    obtain ⟨c, rfl⟩ := hs k y
    obtain ⟨b, hb, h0⟩ := h.acyclic rfl ((X.cochain A).d rfl c)
      ((hz _ _).mp (by rw [← f.comm, hy.d_zero])) (cycle_d ..)
    exact ⟨c - b, by unfold Cycle; rw [map_sub, hb, sub_self],
      by rw [map_sub, (hz _ _).mpr h0, sub_zero, sub_self]; exact bdry_zero⟩

end Subdivides

end OAI.NumberTheory.Transcendence.Betti.Test
