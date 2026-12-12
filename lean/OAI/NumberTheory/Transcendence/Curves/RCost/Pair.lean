module

public import OAI.NumberTheory.Transcendence.Curves.RCost.Supply
public import OAI.NumberTheory.Transcendence.Curves.RCost.TracePoly
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting

/-!
# Trace pairing of sections and jet operations

Eval of coordinate vectors and covectors; station crossing in the trace pairing.
Packing coordinates into raw primal chart matrices and dual probe matrices is deferred.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost

open Polynomial
open scoped PowerSeries

variable {L : Line ℚ} {A : Cover L}
variable {S P M P' M' : Type} (F : A.Frame S)

theorem traced_eq (u : A) : traced u = A.tracePoly u := rfl

theorem pair_eq [Fintype P] (v u : P → A) :
    pair v u = ∑ p, A.tracePoly (v p * u p) := by rw [pair, traced_eq, map_sum]

@[simp] theorem pair_zero_left [Fintype P] (u : P → A) : pair 0 u = 0 := by
  simp [pair_eq]

@[simp] theorem pair_zero_right [Fintype P] (v : P → A) : pair v 0 = 0 := by
  simp [pair_eq]

theorem covector_eq (v : P → A) (s : S) (p : P) :
    covector F v (s,p) = A.tracePoly (v p * F s) := rfl

@[simp] theorem covector_zero (i : S × P) : covector F 0 i = 0 := by
  rcases i with ⟨s,p⟩
  simp [covector_eq]

@[simp] theorem vector_zero (i : S × P) : vector F 0 i = 0 := map_zero (F.coordPoly i.1)

theorem covector_vector [Fintype S] [Fintype P]
    (v u : P → A) (hv : ∀ p, v p ∈ A.reg) (hu : ∀ p, u p ∈ A.reg) :
    ∑ i, covector F v i * vector F u i = pair v u := by
  rw [Fintype.sum_prod_type_right, pair_eq]
  exact Finset.sum_congr rfl fun p _ => (F.tracePoly_mul (hv p) (hu p)).symm

include F in
theorem degree_pair_lt [Fintype P] {m n : ℕ}
    (v u : P → A)
    (hv : ∀ p, v p ∈ A.W (m-1)) (hu : ∀ p, u p ∈ A.W (n-1)) :
    (pair v u).degree < ↑(m+n) := by
  rw [pair, traced_eq]
  have h : ∑ p, v p * u p ∈ A.W ((m-1)+(n-1)) :=
    (A.W _).sum_mem fun p _ => Cover.mul_mem_W (hv p) (hu p)
  exact lt_of_lt_of_le (mem_degreeLT.mp (F.tracePoly_mem h)) (Nat.cast_le.mpr (by omega))

theorem degree_vector_lt {n : ℕ}
    (u : P → A) (hu : ∀ p, u p ∈ A.W (n-1)) (i) :
    (vector F u i).degree < n :=
  lt_of_lt_of_le (mem_degreeLT.mp (F.coordPoly_mem (hu i.2) i.1)) (Nat.cast_le.mpr (by omega))

theorem degree_covector_lt {n D : ℕ} (hw : ∀ s, F.wt s ≤ D)
    (v : P → A) (hv : ∀ p, v p ∈ A.W (n-1)) (i) :
    (covector F v i).degree < ↑(n+D) := by
  rcases i with ⟨s,p⟩
  have := hw s
  rw [covector_eq]
  exact lt_of_lt_of_le (mem_degreeLT.mp (F.tracePoly_mem
    (Cover.mul_mem_W (hv p) (F.mem_W s)))) (Nat.cast_le.mpr (by omega))

def vectorLinear : (P → A) →ₗ[ℚ] (S × P → ℚ[X]) where
  toFun := vector F
  map_add' _ _ := funext fun i => map_add (F.coordPoly i.1) _ _
  map_smul' _ _ := funext fun i => map_smul (F.coordPoly i.1) _ _

def covectorLinear : (P → A) →ₗ[ℚ] (S × P → ℚ[X]) where
  toFun := covector F
  map_add' _ _ := funext fun ⟨s,p⟩ => by simp [covector_eq, add_mul]
  map_smul' _ _ := funext fun ⟨s,p⟩ => by simp [covector_eq]

theorem vector_eq_zero_iff {u : P → A} (hu : ∀ p, u p ∈ A.reg) :
    vector F u = 0 ↔ u = 0 := by
  refine ⟨fun h => funext fun p => F.coordPoly_injective (hu p) A.reg.zero_mem fun s => ?_,
    fun h => ?_⟩
  · simpa [vector] using congrFun h (s,p)
  · subst u
    exact funext (vector_zero F)

section Read
variable [Fintype S] [Fintype P] [Fintype P']

abbrev Crossing (S P M P' M' : Type) := Matrix ((S × P') × M') ((S × P) × M)

variable (f : Crossing S P M P' M' ℚ⟦X⟧)

@[simp] theorem read_zero_left (u : P → A) (b : M') (w : M) : read F 0 u f b w = 0 := by
  simp [read]

@[simp] theorem read_zero_right (v : P' → A) (b : M') (w : M) : read F v 0 f b w = 0 := by
  simp [read]

variable {R T : Type*} [CommRing R] [CommRing T]

def readAt (v : P' → A) (u : P → A) (σ : ℚ[X] →+* R) (m : Crossing S P M P' M' R)
    (b : M') (w : M) : R :=
  ∑ i, σ (covector F v i) * ∑ j, m (i,b) (j,w) * σ (vector F u j)

theorem read_eq_at (v u b w) :
    read F v u f b w = readAt F v u Polynomial.coeToPowerSeries.ringHom f b w := rfl

theorem map_readAt (v : P' → A) (u : P → A) (σ : ℚ[X] →+* R) (τ : R →+* T)
    (m : Crossing S P M P' M' R) (b w) :
    τ (readAt F v u σ m b w) = readAt F v u (τ.comp σ) (m.map τ) b w := by
  simp [readAt]

def readAtLinear (v : P' → A) (u : P → A) (σ : ℚ[X] →+* R) (b : M') (w : M) :
    Crossing S P M P' M' R →ₗ[R] R where
  toFun m := readAt F v u σ m b w
  map_add' _ _ := by simp [readAt, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a _ := by
    simp only [readAt, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Read

theorem covector_eq_zero_iff {v : P → A} (hv : ∀ p, v p ∈ A.reg) :
    covector F v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext p
    apply (A.traceDual F.toBasis).repr.injective
    ext s
    rw [Pi.zero_apply, map_zero, Finsupp.zero_apply,
      ← (A.dual F.toBasis).symm.trace,
      ← F.algebraMap_tracePoly (A.reg.mul_mem (hv p) (F.mem_reg s))]
    rw [← covector_eq F v s p, h, Pi.zero_apply, map_zero]
  · rintro rfl
    exact funext (covector_zero F)

section Point

variable {R : Type} [CommRing R] {σ : ℚ →+* R} {z : R}
  {I : Type} [Fintype I] {x : I → A.Fiber σ z}

include F in
theorem eval_traced (h : A.IsSplitting x) (a : A) (ha : a ∈ A.reg) :
    (traced a).eval₂ σ z = ∑ i, (x i).val a := by
  simpa only [traced_eq, L.eval_t, h.trace] using F.eval₂_tracePoly (L.eval σ z h.good) ha

include F in
theorem eval_pair [Fintype P] (h : A.IsSplitting x) (v u : P → A)
    (hv : ∀ p, v p ∈ A.reg) (hu : ∀ p, u p ∈ A.reg) :
    (pair v u).eval₂ σ z = ∑ i, ∑ p, (x i).val (v p) * (x i).val (u p) := by
  rw [pair, eval_traced F h _ (A.reg.sum_mem (fun p _ => A.reg.mul_mem (hv p) (hu p)))]
  simp

theorem eval_covector (h : A.IsSplitting x) (v : P → A)
    (hv : ∀ p, v p ∈ A.reg) (s : S) (p : P) :
    (covector F v (s,p)).eval₂ σ z = ∑ i, (x i).val (v p) * (x i).val (F s) := by
  unfold covector
  rw [eval_traced F h _ (A.reg.mul_mem (hv p) (F.mem_reg s))]
  simp

theorem eval_vector [Fintype S] (q : A.Fiber σ z)
    (u : P → A) (hu : ∀ p, u p ∈ A.reg) (p : P) :
    ∑ s, q.val (F s) * (vector F u (s,p)).eval₂ σ z = q.val (u p) := by
  simpa only [q.property, mul_comm, vector] using (F.point_eval₂ q.val (hu p)).symm

variable [Fintype P] [Fintype P'] [Fintype S]

/-- If a step acts sheet-by-sheet in fiber coordinates, the read operation
is just pairing on sheets. The hypothesis for each output sheet, state slot
and input basis vector describes a single memory block at a time. -/
theorem readAt_split (h : A.IsSplitting x)
    (v : P' → A) (u : P → A)
    (hv : ∀ p, v p ∈ A.reg) (hu : ∀ p, u p ∈ A.reg)
    (m : Crossing S P M P' M' R) (g : I → Matrix P' P R)
    (b w)
    (hm : ∀ i p' t p, (∑ s, (x i).val (F s) * m ((s,p'),b) ((t,p),w))
      = g i p' p * (x i).val (F t)) :
    readAt F v u (eval₂RingHom σ z) m b w =
      ∑ i, ∑ p', (x i).val (v p') * ∑ p, g i p' p * (x i).val (u p) := by
  simp only [readAt, Fintype.sum_prod_type_right, coe_eval₂RingHom, eval_covector F h v hv,
    Finset.sum_mul, mul_assoc]

  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hm, mul_assoc, ← Finset.mul_sum,
    eval_vector F (x i) u hu]

end Point

section TraceChange

/-! Specialize via `IsChange.tensor` if desired. -/

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
variable {σ : ℚ[X] →+* R} {τ : L.R →+* R} {ι : A →+* B}
variable (h : IsChange τ ι) (hs : ∀ p, τ (algebraMap _ _ p) = σ p)

include h hs

include F in
theorem change_traced (a : A) (ha : a ∈ A.reg) :
    σ (traced a) = Algebra.trace R B (ι a) := by
  rw [traced_eq, ← hs, F.algebraMap_tracePoly ha, h.trace]

include F in
theorem change_pair [Fintype P] (v u : P → A)
    (hv : ∀ p, v p ∈ A.reg) (hu : ∀ p, u p ∈ A.reg) :
    σ (pair v u) = Algebra.trace R B (∑ p, ι (v p) * ι (u p)) := by
  rw [pair, change_traced F h hs _ (A.reg.sum_mem
    (fun p _ => A.reg.mul_mem (hv p) (hu p)))]
  simp

theorem change_covector (v : P → A)
    (hv : ∀ p, v p ∈ A.reg) (s : S) (p : P) :
    σ (covector F v (s,p)) = Algebra.trace R B (ι (v p) * ι (F s)) := by
  unfold covector
  rw [change_traced F h hs _ (A.reg.mul_mem (hv p) (F.mem_reg s)), map_mul]

variable [Fintype S]

theorem change_vector (u : P → A) (hu : ∀ p, u p ∈ A.reg) (p : P) :
    ∑ s, σ (vector F u (s,p)) • ι (F s) = ι (u p) := by
  calc
    _ = ∑ s, τ (F.repr (u p) s) • ι (F s) := by
      simp_rw [vector, ← hs, F.algebraMap_coordPoly (hu p)]
    _ = _ := by simp_rw [← h.smul, ← map_sum, F.toBasis.sum_repr]

theorem readAt_trace [Fintype P] [Fintype P']
    (v : P' → A) (u : P → A)
    (hv : ∀ p, v p ∈ A.reg) (hu : ∀ p, u p ∈ A.reg)
    (m : Crossing S P M P' M' R) (g : Matrix P' P B)
    (b w)
    (hm : ∀ p' t p, (∑ s, m ((s,p'),b) ((t,p),w) • ι (F s)) = g p' p * ι (F t)) :
    readAt F v u σ m b w =
      Algebra.trace R B (∑ p', ι (v p') * ∑ p, g p' p * ι (u p)) := by
  simp only [readAt, Fintype.sum_prod_type_right, change_covector F h hs v hv,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  rw [← change_vector F h hs u hu]
  simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_smul_comm, ← hm]
  rw [Finset.smul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_smul_comm, map_smul, smul_eq_mul]
  ac_rfl

end TraceChange

section Sectors
open MumfordTate.L
open scoped Kronecker

variable {J R : Type} [Fintype J] [CommRing R]
variable [Fintype S] [Fintype P] [Fintype P']
variable (v : P' → A) (u : P → A)
variable {B : Type} [CommRing B] [Algebra R B]

omit [Fintype P] [Fintype P'] in
theorem sectors_act
    (m : Crossing S P M P' M' R)
    (D : J → Matrix S S R) (H : J → Matrix (P' × M') (P × M) R)
    (hm : m = layout (∑ j, D j ⊗ₖ H j))
    (base : S → B) (r : J → B)
    (hD : ∀ j t, ∑ s, D j s t • base s = r j * base t)
    (b w p' t p) :
    ∑ s, m ((s,p'),b) ((t,p),w) • base s =
      (∑ j, H j (p',b) (p,w) • r j) * base t := by
  simp only [hm, layout, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_smul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, ← hD, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [← mul_smul, mul_comm]

theorem readAt_tensor {σ : ℚ[X] →+* R} {τ : L.R →+* R} {ι : A →+* B}
    (h : IsChange τ ι) (hs : ∀ p, τ (algebraMap _ _ p) = σ p)
    (hv : ∀ p, v p ∈ A.reg) (hu : ∀ p, u p ∈ A.reg)
    (m : Crossing S P M P' M' R)
    (D : J → Matrix S S R) (H : J → Matrix (P' × M') (P × M) R)
    (hm : m = layout (∑ j, D j ⊗ₖ H j))
    (r : J → B)
    (hD : ∀ j t, ∑ s, D j s t • ι (F s) = r j * ι (F t)) (b w) :
    readAt F v u σ m b w = Algebra.trace R B
      (∑ p', ι (v p') * ∑ p, (∑ j, H j (p',b) (p,w) • r j) * ι (u p)) :=
  readAt_trace F h hs v u hv hu m
    (Matrix.of fun p' p => ∑ j, H j (p',b) (p,w) • r j) b w
    (sectors_act m D H hm (fun s => ι (F s)) r hD b w)

theorem readAt_sector
    {σ : ℚ →+* R} {z : R} {I : Type} [Fintype I]
    {x : I → A.Fiber σ z} (h : A.IsSplitting x)
    (hv : ∀ p, v p ∈ A.reg) (hu : ∀ p, u p ∈ A.reg)
    (m : Crossing S P M P' M' R)
    (D : J → Matrix S S R) (H : J → Matrix (P' × M') (P × M) R)
    (hm : m = layout (∑ j, D j ⊗ₖ H j))
    [DecidableEq J] (r : I → J)
    (hD : ∀ i j t, ∑ s, (x i).val (F s) * D j s t =
      if j = r i then (x i).val (F t) else 0) (b w) :
    readAt F v u (eval₂RingHom σ z) m b w =
      ∑ i, ∑ p', (x i).val (v p') *
        ∑ p, H (r i) (p',b) (p,w) * (x i).val (u p) := by
  refine readAt_split F h v u hv hu m
    (fun i => Matrix.of fun p' p => H (r i) (p',b) (p,w)) b w ?_
  intro i p' t p
  let a := sectors_act m D H hm (fun s => (x i).val (F s))
    (fun j => if j = r i then 1 else 0)
    (fun j t => by simpa [mul_comm, ite_mul, mul_ite] using hD i j t)
  simpa [mul_comm, ite_mul, mul_ite] using a b w p' t p

end Sectors

section Many
variable [Fintype P] {ρ h : ℝ} {n : ℕ} {Allowed : (P → A) → Prop}

theorem Many.weaken (hm : Many P ρ h n Allowed)
    {ρ' h' : ℝ} {Allowed' : (P → A) → Prop}
    (hρ : ρ ≤ ρ') (hh : h ≤ h')
    (ha : ∀ u, Allowed u → (∀ p, u p ∈ A.W (n-1)) →
      (∀ p (s : A.Pt (algebraMap ℚ ℂ)), ‖A.z s‖ ≤ 1 → ‖s (u p)‖ ≤ Real.exp h) →
      Allowed' u) :
    Many P ρ' h' n Allowed' := by
  obtain ⟨r,u,hr,hi,hA,hw,hs⟩ := hm
  refine ⟨r,u,le_trans ?_ hr,hi,(fun i => ha _ (hA i) (hw i) (hs i)),hw,
    fun i p s hz => le_trans (hs i p s hz) (Real.exp_le_exp.mpr hh)⟩
  gcongr

variable {P' : Type} [Fintype P']

theorem Many.reindex (hm : Many P ρ h n Allowed) (e : P' ≃ P) :
    Many P' ρ h n (fun v => Allowed (fun p => v (e.symm p))) := by
  obtain ⟨r,u,hr,hi,hA,hw,hs⟩ := hm
  refine ⟨r,fun i p => u i (e p), by rwa [Fintype.card_congr e], ?_, by simpa,
    (fun i p => hw i (e p)), fun i p => hs i (e p)⟩
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro c hc
  apply hi
  ext p
  simpa using congrFun hc (e.symm p)

variable {I : Type} [Fintype I]

/-- Identical to the witnesses of Many but allowing the full set I of
columns (padding the family with repeats). -/
structure Spans (ρ h : ℝ) (n : ℕ) (u : I → P → A) : Prop where
  mem (i p) : u i p ∈ A.W (n-1)
  small (i p) (s : A.Pt (algebraMap ℚ ℂ)) : ‖A.z s‖ ≤ 1 → ‖s (u i p)‖ ≤ Real.exp h
  indep : ∃ (r : ℕ) (ι : Fin r → I), (1-ρ)*Fintype.card I ≤ (r:ℝ) ∧
    LinearIndependent ℚ (u ∘ ι)

theorem Many.spans (hm : Many P ρ h n Allowed)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hi : Fintype.card I = n * A.deg * Fintype.card P) :
    ∃ u : I → P → A, Spans ρ h n u ∧ ∀ i, Allowed (u i) := by
  obtain ⟨r,u,hr,hu,ha,hw,hs⟩ := hm
  let N := Fintype.card I
  have hr' : (1-ρ) * N ≤ (r:ℝ) := by simpa [N, hi, mul_assoc] using hr
  have hn : (1-ρ) * N ≤ (min N r : ℕ) := by
    rw [Nat.cast_min, le_min_iff]
    exact ⟨mul_le_of_le_one_left (by positivity) (by linarith), hr'⟩
  let e : I ≃ Fin N := Fintype.equivFin I
  have pos (i : I) : 0 < r := by
    have hN : 0 < N := Fin.pos (e i)
    exact_mod_cast ((mul_pos (by linarith) (by positivity)).trans_le hr')
  let f : I → Fin r := fun i => ⟨(e i).val % r, Nat.mod_lt _ (pos i)⟩
  let j : Fin (min N r) → I := fun k => e.symm (Fin.castLE (min_le_left ..) k)
  refine ⟨u ∘ f, ⟨fun i => hw (f i), fun i => hs (f i), _, j, hn, ?_⟩, fun i => ha (f i)⟩
  refine hu.comp (f ∘ j) ?_
  have eq (k) : ((f ∘ j) k).val = k.val := by
    have : k.val < r := k.isLt.trans_le (min_le_right ..)
    simp [f,j,Nat.mod_eq_of_lt this]
  intro k l hkl
  exact Fin.ext (by rw [← eq, hkl, eq])

omit [Fintype P] in
theorem Spans.reg {u : I → P → A} (hu : Spans ρ h n u) (i p) : u i p ∈ A.reg :=
  (hu.mem i p).1

end Many

/-- Rank bound for packing any section-injective polynomial chart. -/
theorem Spans.rank {I J : Type} [Fintype I]
    {ρ h : ℝ} {n : ℕ} {u : I → P → A} (hu : Spans ρ h n u)
    (g : (P → A) →ₗ[ℚ] (J → ℚ[X]))
    (hg : ∀ w, (∀ p, w p ∈ A.reg) → g w = 0 → w = 0)
    (d : ℕ) (hd : ∀ i j, (g (u i) j).degree < d) :
    (1-ρ)*Fintype.card I ≤
      ((Matrix.of fun j : Fin d × J => fun i => (g (u i) j.2).coeff j.1).rank : ℝ) := by
  obtain ⟨r,f,hr,hf⟩ := hu.indep
  let C : Matrix (Fin d × J) I ℚ := Matrix.of fun j i => (g (u i) j.2).coeff j.1
  change _ ≤ (C.rank : ℝ)
  apply hr.trans
  apply Nat.cast_le.mpr
  apply le_trans _ (C.rank_submatrix_le id f)
  suffices LinearIndependent ℚ (C.submatrix id f).col by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card this, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro a ha
  apply hf
  apply hg
  · intro p
    rw [Finset.sum_apply]
    apply (A.reg.restrictScalars ℚ).sum_mem
    intro i _
    exact (A.reg.restrictScalars ℚ).smul_mem (hu.reg _ p) _
  ext j k
  simp [Finset.sum_apply, Polynomial.finsetSum_coeff]
  by_cases hk : k < d
  · simpa [Finset.sum_apply, C] using congrFun ha (⟨k,hk⟩, j)
  · exact Finset.sum_eq_zero fun i _ => by
      rw [(Polynomial.degree_lt_iff_coeff_zero ..).mp (hd (f i) j) k (by omega), mul_zero]

end RCost
end OAI.NumberTheory.Transcendence.Curves
