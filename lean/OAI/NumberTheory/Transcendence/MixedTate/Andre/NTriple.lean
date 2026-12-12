module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NReversal
public import OAI.NumberTheory.Transcendence.Geo.Kahler.LefFurther

/-! # The sl₂ model of Weyl on total cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

open Analytic.Kahler Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Sl

variable {X : SP} {L : X.H ℚ 2} {i j : ℤ}

/-- Lowering map in one degree. On the string of length n starting at a primitive
it takes step r+1 to (r+1)(n−r) times step r. -/
def step (L : X.H ℚ 2) (n : ℕ) : ∀ (r : ℕ), r*2 + ((X.dim : ℤ)-n)=i →
    (X.H ℚ ((X.dim : ℤ)-n) →ₗ[ℚ] X.H ℚ (i-2))
  | 0, _ => 0
  | r+1, _ => (((r : ℚ)+1) * (n-r)) • pw L r (by omega)

def down (hl : HL L) (i : ℤ) : X.H ℚ i →ₗ[ℚ] X.H ℚ (i-2) :=
  (hl.exists_linear_string (i := i) (low X ℚ) (fun n r _ e => step L n r e)).choose

lemma down_pw (hl : HL L) {n : ℕ} {u} (hu : Prim L n u)
    {r : ℕ} (hr : r ≤ n+1) (e : r*2 + ((X.dim : ℤ)-n)=i) :
    down hl i (pw L r e u) = step L n r e u := by
  rcases hr.lt_or_eq with hr | rfl
  · exact (hl.exists_linear_string (i := i) (low X ℚ)
      (fun n r _ e => step L n r e)).choose_spec n r (by omega) e u hu
  · rw [pw_vanish hu _ (by omega)]
    simp [step]

open scoped DirectSum

abbrev Total (X : SP) := ⨁ i, X.H ℚ i

def incl (i : ℤ) : X.H ℚ i →ₗ[ℚ] Total X := DirectSum.lof _ _ _ i

lemma total_ind {P : Total X → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (inc : ∀ i x, P (incl i x))
    (x : Total X) : P x :=
  DirectSum.induction_on x zero inc add

lemma incl_inj (i : ℤ) : Injective (incl (X := X) i) :=
  DirectSum.of_injective ..

lemma total_ext {p q : End ℚ (Total X)} (h : ∀ i x, p (incl i x) = q (incl i x)) : p = q :=
  LinearMap.ext (total_ind (by simp) (fun _ _ a b => by rw [map_add,map_add,a,b]) h)

def h (X : SP) : End ℚ (Total X) :=
  DirectSum.toModule _ _ _ (fun i => ((i : ℚ)-X.dim) • incl i)

def e (L : X.H ℚ 2) : End ℚ (Total X) :=
  DirectSum.toModule _ _ _ (fun _ => incl _ ∘ₗ cupH rfl L)

def f (hl : HL L) : End ℚ (Total X) :=
  DirectSum.toModule _ _ _ (fun _ => incl _ ∘ₗ down hl _)

lemma h_incl (x : X.H ℚ i) : h X (incl i x) = ((i : ℚ) - X.dim) • incl i x := by
  simp [incl, h]

lemma e_incl (L : X.H ℚ 2) (d : 2+i=j) (x : X.H ℚ i) :
    e L (incl i x) = incl j (cupH d L x) := by
  subst j
  simp [incl, e]

lemma f_incl (hl : HL L) (x : X.H ℚ i) : f hl (incl i x) = incl _ (down hl i x) := by
  simp [incl, f]

lemma ef_str (hl : HL L) {n : ℕ} {u} (hu : Prim L n u)
    {r : ℕ} (hr : r ≤ n) (d : r*2 + ((X.dim : ℤ)-n)=i) :
    e L (f hl (incl i (pw L r d u))) =
      ((r : ℚ)*(n+1-r)) • incl i (pw L r d u) := by
  rw [f_incl, down_pw hl hu (by omega)]
  cases r with
  | zero => simp [step]
  | succ r =>
    rw [step, LinearMap.smul_apply, map_smul, map_smul,
      e_incl _ (show _ = i by omega), ← pw_succ _ _ d, Nat.cast_succ]
    module

lemma fe_str (hl : HL L) {n : ℕ} {u} (hu : Prim L n u)
    {r : ℕ} (hr : r ≤ n) (d : r*2 + ((X.dim : ℤ)-n)=i) :
    f hl (e L (incl i (pw L r d u))) =
      (((r : ℚ)+1)*(n-r)) • incl i (pw L r d u) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j-2 := ⟨i+2, by omega⟩
  rw [e_incl _ (show _ = j by omega), ← pw_succ _ _ (by omega),
    f_incl, down_pw hl hu (by omega), step, LinearMap.smul_apply, map_smul]

lemma ef (hl : HL L) : ⁅e L,f hl⁆ = h X := by
  refine total_ext (fun i x => ?_)
  induction x using hl.ind with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | str n r hr d u hu =>
    rw [h_incl, Ring.lie_def, LinearMap.sub_apply, End.mul_apply, End.mul_apply,
      ef_str hl hu hr, fe_str hl hu hr]
    subst i
    push_cast
    module

lemma nil (hl : HL L) (k : ℤ) (hk : k = 2 ∨ k = -2) (p : End ℚ (Total X))
    (hp : ∀ i x, ∃ y, p (incl i x) = incl (k+i) y) : IsNilpotent p := by
  refine ⟨2*X.dim+1, total_ext (fun i x => ?_)⟩
  have bound {j : ℤ} {x : X.H ℚ j} (hx : x ≠ 0) : 0 ≤ j ∧ j ≤ 2*X.dim :=
    ⟨le_of_not_gt fun h => hx ((low _ _ _ h).allEq ..),
      le_of_not_gt fun h => hx ((hl.high h).allEq ..)⟩
  have step (n : ℕ) : ∃ y, (p^n) (incl i x) = incl (n*k+i) y := by
    induction n with
    | zero =>
      rw [pow_zero,Nat.cast_zero,zero_mul,zero_add]
      exact ⟨x,rfl⟩
    | succ n ih =>
      obtain ⟨y,ey⟩ := ih
      rw [pow_succ', End.mul_apply, ey, Nat.cast_succ, add_mul, one_mul,
        add_comm _ k, add_assoc]
      exact hp _ y
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨y,ey⟩ := step (2*X.dim+1)
  have hy : y = 0 := by
    by_contra hy
    have := bound hx
    have := bound hy
    rcases hk with rfl|rfl <;> omega
  rw [ey, hy, map_zero]
  rfl

def triple (hl : HL L) : LefTriple ℚ (Total X) where
  h := h X
  e := e L
  f := f hl
  he := total_ext (fun i x => by
    rw [Ring.lie_def, LinearMap.sub_apply, End.mul_apply, End.mul_apply,
      LinearMap.smul_apply, e_incl _ rfl, h_incl, h_incl, map_smul, e_incl _ rfl]
    push_cast
    module)
  hf := total_ext (fun i x => by
    rw [Ring.lie_def, LinearMap.sub_apply, End.mul_apply, End.mul_apply,
      LinearMap.smul_apply, f_incl, h_incl, h_incl, map_smul, f_incl]
    push_cast
    module)
  ef := ef hl
  nil_e := nil hl _ (.inl rfl) _ (fun _ x => ⟨_,e_incl L rfl x⟩)
  nil_f := nil hl _ (.inr rfl) _ (fun i x => by
    rw [show -2+i=i-2 by omega]
    exact ⟨_,f_incl hl x⟩)

variable {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

lemma W_map (hl : HL L) (T : LefTriple ℚ M) (v : ∀ i, X.H ℚ i →ₗ[ℚ] M)
    (hh : ∀ i x, T.h (v i x) = ((i : ℚ)-X.dim) • v i x)
    (he : ∀ i x, T.e (v i x) = v _ (cupH rfl L x))
    (d : i+j = 2 * X.dim) (x : X.H ℚ i) :
    T.weyl (v i x) = v j (W L d x) := by
  have pow {i j : ℤ} (r : ℕ) (e : r*2 + i = j) (u : X.H ℚ i) :
      v j (pw L r e u) = (T.e ^ r) (v i u) := by
    induction r generalizing j with
    | zero =>
      obtain rfl : i = j := by omega
      rw [pw_zero, pow_zero]; rfl
    | succ r ih =>
      obtain rfl : j = 2 + (r*2 + i) := by omega
      rw [pw_succ L r e rfl, ← he, ih, pow_succ']; rfl
  induction x using hl.ind with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | str n r hr a u hu =>
    rw [pow, W, rev_str hl wc d n r hr a u hu, map_smul, pow]
    apply T.weyl_string _ _ hr
    · rw [hh]; push_cast; module
    · rw [← pow _ rfl, pw_vanish hu _ (by omega), map_zero]

lemma nilProd {p : End ℚ M} {q : End ℚ N} (hp : IsNilpotent p) (hq : IsNilpotent q) :
    IsNilpotent (p.prodMap q) := by
  have power (n : ℕ) : p.prodMap q ^ n = (p^n).prodMap (q^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,pow_zero]; rfl
    | succ n ih => rw [pow_succ, ih, LinearMap.prodMap_mul, pow_succ, pow_succ]
  obtain ⟨m,hm⟩ := hp
  obtain ⟨n,hn⟩ := hq
  exact ⟨max m n, by
    rw [power, pow_eq_zero_of_le (le_max_left _ _) hm,
      pow_eq_zero_of_le (le_max_right _ _) hn]
    rfl⟩

lemma lieProd (p a : End ℚ M) (q b : End ℚ N) :
    ⁅p.prodMap q,a.prodMap b⁆ = (⁅p,a⁆).prodMap (⁅q,b⁆) := rfl

def prod (A : LefTriple ℚ M) (B : LefTriple ℚ N) : LefTriple ℚ (M × N) where
  h := A.h.prodMap B.h
  e := A.e.prodMap B.e
  f := A.f.prodMap B.f
  he := by rw [lieProd, A.he, B.he]; rfl
  hf := by rw [lieProd, A.hf, B.hf]; rfl
  ef := by rw [lieProd, A.ef, B.ef]
  nil_e := nilProd A.nil_e B.nil_e
  nil_f := nilProd A.nil_f B.nil_f

end Sl

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
