module

public import OAI.NumberTheory.Transcendence.Geo.SA.Sweep
import Mathlib.Order.Interval.Set.IsoIoo

/-! # Triangulation

Induct on cube dimension. A finite semialgebraic coloring reduces
to polynomial sign tests by QE. We apply a polynomial shear, ranging
over a compact cylinder and sweeping through the cube (which is embedded
as a closed subset of the cylinder).

High powers in the shear (as in Noether normalization) give constant
vertical degree for the product polynomial. Thus we get a continuous
stack of levels permitting triangulation respecting all tests; see
`Sweep`, `Layer`, `Cut`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo.Cut

open Set Topology
open scoped unitInterval

namespace Shear

open Polynomial

variable {n : ℕ}

local notation "D" => Fin (n + 1)

def weight (b : ℕ) (v : Fin n → ℕ) := ∑ i, v i * b ^ i.val

lemma weight_succ (b : ℕ) (v : D → ℕ) :
    weight b v = v 0 + weight b (fun i => v i.succ) * b := by
  unfold weight
  rw [Fin.sum_univ_succ]
  simp [pow_succ, ← mul_assoc, Finset.sum_mul]

lemma digit {b : ℕ} {v w : Fin n → ℕ} (hv : ∀ i, v i < b) (hw : ∀ i, w i < b)
    (h : weight b v = weight b w) : v = w := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    rw [weight_succ, weight_succ] at h
    have e := congrArg (· % b) h
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hv 0), Nat.mod_eq_of_lt (hw 0)] at e
    rw [e] at h
    have he := Nat.eq_of_mul_eq_mul_right ((Nat.zero_le _).trans_lt (hv 0)) (Nat.add_left_cancel h)
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ i => exact congrFun (ih (v := fun i => v i.succ) (w := fun i => w i.succ)
        (fun _ => hv _) (fun _ => hw _) he) i

variable {k : Set ℝ}

local notation "R" => Subring.closure k

lemma weighted {p : MvPolynomial D R} (hp : p ≠ 0) {b} (hb : p.totalDegree < b) :
    ∃ d : ℕ, ∀ z : D → ℝ[X], (∀ i, (z i).degree = ↑(b ^ i.val)) →
      (p.eval₂ (C.comp (R).subtype) z).degree = ↑d := by
  have bound (v) (hv : v ∈ p.support) (i) : v i < b :=
    (MvPolynomial.monomial_le_degreeOf i hv).trans_lt
      ((MvPolynomial.degreeOf_le_totalDegree p i).trans_lt hb)
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_eq_sup p.support (MvPolynomial.support_nonempty.mpr hp)
    (fun v => (weight b v : WithBot ℕ))
  refine ⟨weight b u, fun z hz => ?_⟩
  let t := fun v : D →₀ ℕ =>
    (C.comp (R).subtype) (p.coeff v) * v.prod fun i j => z i ^ j
  have deg v (hv : v ∈ p.support) : (t v).degree = ↑(weight b v) := by
    unfold t weight
    have hc : (R).subtype (p.coeff v) ≠ 0 := fun h =>
      MvPolynomial.mem_support_iff.mp hv (Subtype.ext h)
    rw [degree_mul, RingHom.comp_apply, degree_C hc, zero_add,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), degree_prod, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degree_pow, hz]
    exact (WithBot.coe_nsmul _ _).symm
  rw [MvPolynomial.eval₂_eq]
  change (p.support.sum t).degree = _
  rw [degree_sum_eq_of_disjoint]
  · exact (Finset.sup_congr rfl deg).trans hu
  · intro v hv w hw h e
    change (t v).degree = (t w).degree at e
    rw [deg v hv.1, deg w hw.1] at e
    exact h (DFunLike.coe_injective (digit (bound v hv.1) (bound w hw.1) (WithBot.coe_eq_coe.mp e)))

local notation "Cyl" => (Fin n → I) × I

def offset (x : Fin n → I) : D → ℝ :=
  Fin.cons 0 (fun i => 2 * (x i : ℝ) - 1)

@[local fun_prop] lemma continuous_offset : Continuous (offset (n := n)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases
  · exact continuous_const
  · simp only [offset, Fin.cons_succ]
    fun_prop

@[local sadef] lemma sa_offset : SA k (offset (n := n)) := by unfold offset; sadef

def scan (b : ℕ) (z : Cyl) (i : D) : ℝ :=
  (z.2 : ℝ) ^ (b ^ i.val) + offset z.1 i

lemma continuous_scan (b : ℕ) : Continuous (scan (n := n) b) := by unfold scan; fun_prop
lemma sa_scan (b : ℕ) : SA k (scan (n := n) b) := by unfold scan; sadef

local notation "ρ" => Subring.subtype R
local notation "M" => MvPolynomial D R

lemma continuous_eval (p : M) : Continuous (fun x => p.eval₂ ρ x) := by
  simp only [MvPolynomial.eval₂_eq]; fun_prop

lemma sa_eval (p : M) : SA k (fun x => p.eval₂ ρ x) :=
  SA.mv_eval₂ p SA.self fun _ => SA.const (SA.const_closure (p.coeff _).property)

/-- Sweep a nonzero multivariate polynomial by a cylinder scan. -/
lemma sweep {p : M} (hp : p ≠ 0) : ∃ b : ℕ, Swept k (fun z => p.eval₂ ρ (scan b z)) := by
  let b := p.totalDegree + 1
  obtain ⟨d,hd⟩ := weighted hp (show p.totalDegree < b from Nat.lt_succ_self _)
  let P : Polynomial M := p.eval₂ (C.comp MvPolynomial.C)
    (fun i => X ^ (b ^ i.val) + C (MvPolynomial.X i))
  let e := fun x : Fin n → I => MvPolynomial.eval₂Hom ρ (offset x)
  let z := fun x (i : D) => X ^ (b ^ i.val) + C (offset x i)
  have eqn (x) : P.map (e x) = p.eval₂ (C.comp ρ) (z x) := by
    change mapRingHom (e x) (p.eval₂ _ _) = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext; simp [e]
    · funext; simp [e,z]
  have deg (x) : (P.map (e x)).degree = ↑d := by
    rw [eqn]
    apply hd
    intro i
    exact degree_X_pow_add_C (by unfold b; positivity) _
  have eq : (fun v : Cyl => (P.map (e v.1)).eval v.2.val) =
      fun v => p.eval₂ ρ (scan b v) := by
    funext v
    rw [eqn]
    change evalRingHom _ (p.eval₂ _ _) = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext; simp
    · funext; simp [z,scan]
  refine ⟨b,?_⟩
  rw [← eq]
  exact Swept.of_polynomial e (fun r => (continuous_eval r).comp continuous_offset)
    (fun r => (sa_eval r).comp sa_offset) P d deg

lemma injective (b : ℕ) : Function.Injective (scan (n := n) b) := by
  rintro ⟨x,t⟩ ⟨x',t'⟩ h
  obtain rfl : t = t' := Subtype.ext (by simpa [scan, offset] using congrFun h 0)
  obtain rfl : x = x' := by
    funext i
    exact Subtype.ext (by simpa [scan, offset] using congrFun h i.succ)
  rfl

def box (x : D → I) (i : D) : ℝ := (x i : ℝ)
lemma sa_box : SA k (box (n := n)) := by unfold box; sadef
lemma injective_box : Function.Injective (box (n := n)) :=
  fun _ _ e => funext fun _ => Subtype.ext (congrFun e _)

lemma embed (k : Set ℝ) (b : ℕ) :
    ∃ e : (D → I) → Cyl, SA k e ∧ IsClosedEmbedding e ∧ ∀ x, scan b (e x) = box x := by
  let r (x : D → I) (i : Fin n) :=
    ((x i.succ : ℝ) + 1 - (x 0 : ℝ) ^ (b ^ i.succ.val)) / 2
  have hr x i : r x i ∈ I := by
    have h := (x i.succ).property
    have hp : (x 0 : ℝ) ^ (b ^ i.succ.val) ∈ I :=
      ⟨pow_nonneg (x 0).property.1 _, pow_le_one₀ (x 0).property.1 (x 0).property.2⟩
    unfold r
    constructor <;> linarith only [h.1,h.2,hp.1,hp.2]
  let e (x : D → I) : Cyl := (fun i => ⟨r x i,hr x i⟩, x 0)
  have eq (x) : scan b (e x) = box x := by
    funext i
    cases i using Fin.cases
    · simp [scan, e, offset, box]
    · simp only [scan, e, offset, box, Fin.cons_succ, r]; ring
  have hc : Continuous e := by unfold e r; fun_prop
  exact ⟨e, by unfold e r; sadef, hc.isClosedEmbedding
    (fun x y h => injective_box (by rw [← eq, ← eq, h])), eq⟩

lemma modeled [SA.QE] (t : Tri k (Fin n → I))
    {B : Type} [Finite B] (p : B → (D → ℝ) → Prop) (hp : ∀ i, SA k (p i)) :
    ∃ (b : ℕ) (ι : Type) (_ : Finite ι) (f : Cyl → ι → I), Model k f ∧
      ∀ i, Detect f (fun z => p i (scan b z)) := by
  classical
  let := Fintype.ofFinite B
  choose tests htests using fun i => (hp i).qf.tests
  let s : Finset M := (Finset.univ.biUnion tests).erase 0
  obtain ⟨b,hb⟩ := sweep (p := ∏ q ∈ s, q)
    (Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_erase.mp h).1)
  change Swept k (fun z => MvPolynomial.eval₂Hom ρ (scan b z) _) at hb
  simp only [map_prod] at hb
  obtain ⟨ι,_,f,m,h⟩ := t.positive s (fun q z => q.eval₂ ρ (scan b z))
    (fun q => (continuous_eval q).comp (continuous_scan _))
    (fun q => (sa_eval q).comp (sa_scan _)) hb
  refine ⟨b,ι,inferInstance,f,m,fun i _ _ e => htests i _ _ fun q hq => ?_⟩
  by_cases hz : q = 0
  · simp [hz]
  exact h q (Finset.mem_erase.mpr ⟨hz,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩⟩) e

lemma step [SA.QE] (t : Tri k (Fin n → I)) : Tri k (D → I) := by
  intro B _ p hp
  -- Use image colors in real space, including membership in box.
  let q (i : B) z := ∃ x, p i x ∧ box x = z
  obtain ⟨b,ι,_,f,m,h⟩ := modeled t
    (fun i : Option B => i.elim (· ∈ range box) q) (by
      rintro (_|i)
      · exact sa_box.range
      · change SA k (q i); unfold q box; sadef)
  obtain ⟨e,hs,he,eq⟩ := embed (n := n) k b

  have de : Detect f (· ∈ range e) := by
    have eqv (z) : z ∈ range e ↔ scan b z ∈ range box :=
      ⟨by rintro ⟨x,rfl⟩; exact ⟨x,(eq x).symm⟩,
        fun ⟨x,hx⟩ => ⟨x, injective b ((eq x).trans hx)⟩⟩
    exact fun _ _ a => (eqv _).trans ((h none a).trans (eqv _).symm)
  refine ⟨ι,inferInstance,_,m.comp he hs de,fun i x y a => ?_⟩
  have eqv (x) : q i (scan b (e x)) ↔ p i x := by
    rw [eq]
    exact ⟨fun ⟨_,h,h'⟩ => (injective_box h') ▸ h, fun h => ⟨_,h,rfl⟩⟩
  exact (eqv x).symm.trans ((h (some i) a).trans (eqv y))

end Shear

public theorem triangulateCube [SA.QE] (k : Set ℝ) (n : ℕ) : Tri k (Fin n → I) := by
  induction n with
  | succ n ih => exact Shear.step ih
  | zero =>
    intro B _ p _
    refine ⟨Fin 0, inferInstance, id, ⟨.id, SA.self, univ, ?_⟩,
      fun i x y _ => by rw [Subsingleton.elim x y]⟩
    ext x
    rw [range_id]
    exact iff_of_true trivial (subset_univ _)

variable {k : Set ℝ} {X : Type} [TopologicalSpace X] [SACoord X]

lemma squash (k : Set ℝ) : ∃ f : ℝ → I, IsEmbedding f ∧ SA k f := by
  let g (x : ℝ) := (orderIsoIooNegOneOne ℝ x).val
  have eg : IsEmbedding g :=
    IsEmbedding.subtypeVal.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding
  have hg : SA k g := by
    unfold g orderIsoIooNegOneOne
    change SA k (fun x : ℝ => x / (1 + |x|))
    sadef
  have h (x) : (g x + 1)/2 ∈ I := by
    have h : -1 < g x ∧ g x < 1 := (orderIsoIooNegOneOne ℝ x).property
    constructor <;> linarith only [h.1,h.2]
  have e : IsEmbedding (fun y : ℝ => (y+1)/2) :=
    .of_leftInverse (f := fun z => z*2 - 1) (fun _ => by dsimp; ring) (by fun_prop) (by fun_prop)
  exact ⟨_,(e.comp eg).codRestrict _ h, SA.subtype_iff.mpr ((hg.add SA.one).div (SA.ofNat 2))⟩

public lemma into_cube (k : Set ℝ) [SASpace k X] :
    ∃ (n : ℕ) (f : X → Fin n → I), IsEmbedding f ∧ SA k f := by
  obtain ⟨n,g,hg,eg⟩ := SASpace.exists_embedding k X
  obtain ⟨t,e,h⟩ := squash k
  exact ⟨n,fun x i => t (g x i), (IsEmbedding.piMap fun _ => e).comp eg, by sadef⟩

/-- In the order complex on `K` (subposet of finite vertex type `V`),
the union of open simplices whose greatest vertex lies in `A`. -/
@[expose] public def region {V : Type} [Fintype V] [PartialOrder V] (K A : Set V) :
    Set (barycentricSimplex V) :=
  {w | IsChain (· ≤ ·) (face w) ∧ face w ⊆ K ∧ ∃ i ∈ A, IsGreatest (face w) i}

lemma greatest {ι : Type} (x : ι → I) : IsGreatest (cuts x) (support x) :=
  ⟨support_mem _, fun _ => subset_support⟩

lemma image_region {Y : Type} {ι : Type} [Finite ι] [Fintype (Set ι)]
    {f : Y → ι → I} {K : Set (Set ι)} (hr : range f = realization K)
    {s : Set Y} (hd : Detect f (· ∈ s)) :
    (weights ∘ f) '' s = region K ((support ∘ f) '' s) := by
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    unfold region
    rw [mem_ofPred, Function.comp_apply, face_weights]
    exact ⟨chain _, (hr ▸ mem_range_self y : f y ∈ realization K), _, mem_image_of_mem _ hy, greatest _⟩
  · rintro w ⟨hc,hK,_,⟨y,hy,rfl⟩,hg⟩
    have h := mem_orderComplex.mpr ⟨hc,hK⟩
    rw [← hr] at h
    obtain ⟨_,⟨z,rfl⟩,rfl⟩ := h
    rw [face_weights] at hg
    exact ⟨z,(hd (hg.unique (greatest _))).mp hy,rfl⟩

/-- **Semialgebraic triangulation.** Embed the space and any given finite
family of semialgebraic subsets as regions of an order complex on a finite
poset. In particular they are all unions of open simplices. -/
public theorem triangulation [SA.QE] [SASpace k X]
    {B : Type} [Finite B] (s : B → Set X) (hs : ∀ b, SA k (· ∈ s b)) :
    ∃ (V : Type) (_ : Fintype V) (_ : PartialOrder V) (f : X → barycentricSimplex V) (K : Set V),
      IsEmbedding f ∧ SA k f ∧ (∃ A, range f = region K A) ∧
      ∀ b, ∃ A, f '' s b = region K A := by
  obtain ⟨n,e,ee,he⟩ := into_cube (X := X) k
  obtain ⟨ι,_,g,m,hd⟩ := triangulateCube k n
    (fun i => (· ∈ e '' Option.elim i univ s)) (by
      rintro (_|b)
      · simpa using he.range
      · change SA k (fun y => ∃ x ∈ s b, e x = y); sadef)
  obtain ⟨K,hK⟩ := m.realized
  let := Fintype.ofFinite (Set ι)
  refine ⟨Set ι,_,inferInstance,(weights ∘ g) ∘ e,K,(weights_embedding.comp m.emb).comp ee,
    (sa_weights.comp m.sa).comp he, ?_, ?_⟩
  · rw [← image_univ, image_comp]
    exact ⟨_, image_region hK (hd none)⟩
  · intro b; rw [image_comp]
    exact ⟨_, image_region hK (hd (some b))⟩

end OAI.NumberTheory.Transcendence.Geo.Cut
