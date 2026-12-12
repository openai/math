module

public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Quotient
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Pivot
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.IntegralDiagram

/-!
# Realizing screens with seed flags

The formal-series calculation for the top and depth-`m` levels
of our generated flag. In de Rham coordinates throughout.

Setup:
* A main deformation has transport `H` (so its step 0 is
  spanned by the empty column of the inverse).
* We use cyclicity: the top lines of a finite nonempty list
  of main deformations span generically.
* The auxiliary pairs are deformed so that the relevant two
  coordinates of a pair have ratio prescribed by a log slope.

Then for a cube test:
* the sum of step-0 images contains the cube input generically,
* the sum of depth-`m` images is killed by the alternating cube row,
  since one of the `m+1` pairs is read at its step-0 column.

Eye tests use just the designated deformation (instead of varying
over the cyclic list).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Holonomy Specialization Osculation Matrix PowerSeries

variable {K : IntermediateField ℚ ℂ} {n m : ℕ}

local notation "B" => ℂ⟦X⟧

@[expose] public section

/-- Condition on inverse transports along auxiliary arcs. -/
structure Impulse (hn : 1 ≤ n) (b : Pair m → K)
    (P : Aux m → GL (W n) B) : Prop where
  base : ∀ r, (P r).val emptyW emptyW = 1
  motion : ∀ r, (P r).val (letter hn) emptyW =
    -logLine (if r.2 then (b r.1 : ℂ) else 1)

end

def amplitude (hn : 1 ≤ n) (P : Aux m → GL (W n) B)
    (u : Vert m) (w : Ix n (Aux m)) : B :=
  (tensorFamily P).val (auxWord hn u) w

def weight (b : Pair m → K) (u : Vert m) : B :=
  ∏ i, if u i then Osculation.lift (logSlope (b i)) else 1

def pulse : B := -logLine 1

lemma pulse_ne : pulse ≠ 0 := neg_ne_zero.mpr logLine_one_ne_zero

namespace Impulse

def component (hn : 1 ≤ n) (P : Aux m → GL (W n) B)
    (w : Ix n (Aux m)) (i : Pair m) (t : Bool) :=
  ∏ j, (P (i,j)).val (pairWord hn t j) (w (i,j))

variable {hn : 1 ≤ n} {P : Aux m → GL (W n) B} {b : Pair m → K}

lemma factor (u : Vert m) (w : Ix n (Aux m)) :
    amplitude hn P u w = ∏ i, component hn P w i (u i) := by
  rw [amplitude, tensorFamily_val, MatrixApprox.piKronecker_apply, Fintype.prod_prod_type]
  rfl

lemma component_blank (h : Impulse hn b P) (w : Ix n (Aux m))
    (i : Pair m) (hi : ∀ j, w (i,j) = emptyW) (t : Bool) :
    component hn P w i t = (if t then Osculation.lift (logSlope (b i)) else 1) * pulse := by
  have slope : Osculation.lift (logSlope (b i)) = logSlope (b i : ℂ) :=
    map_logSlope (algebraMap K ℂ) _
  cases t <;> simp [component, hi, pairWord, h.base, h.motion, slope, pulse, logSlope_mul]

lemma amplitude_empty (h : Impulse hn b P) (u : Vert m) :
    amplitude hn P u emptyIx = weight b u * pulse ^ (m+1) := by
  rw [factor]
  simp_rw [fun i => h.component_blank emptyIx i (fun _ => rfl)]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp [weight, Pair]

lemma alternating (h : Impulse hn b P) (w : Ix n (Aux m))
    (i : Pair m) (hi : ∀ j, w (i,j) = emptyW) :
    ∑ u, cubeRow (logSlope ∘ b) u * amplitude hn P u w = 0 := by
  simp only [cubeRow, Function.comp_apply, factor, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k (t : Bool) =>
    (if t then 1 else -Osculation.lift (logSlope (b k))) * component hn P w k t)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [h.component_blank w i hi]

end Impulse

variable {ι α Test Cyc : Type} [Fintype ι] [DecidableEq ι]

local notation "I" => Ix n ι
local notation "src" => Src n ι m Test Cyc
local notation "mid" => Mid n ι m Test

@[expose] public section

/-- Base change of the inverse transport matrix to complex series. -/
def backward (U : GL I K⟦X⟧) : Matrix I I B :=
  (U⁻¹).val.map Osculation.lift

/-- Finite cyclicity test on row vectors. -/
def Cyclic (H : α → GL I K⟦X⟧) (a : Cyc → α) : Prop :=
  ∀ v : I → B,
    (∀ c, (v ᵥ* backward (H (a c))) emptyIx = 0) → v = 0

def chooseRay (a : Cyc → α) (s : PathTest K I α m) (c : Cyc) :=
  s.eye.getD (a c)

end

lemma forward_backward (U : GL I K⟦X⟧) :
    U.val.map Osculation.lift * backward U = 1 := by
  rw [backward, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]

lemma backward_forward (U : GL I K⟦X⟧) :
    backward U * U.val.map Osculation.lift = 1 := by
  rw [backward, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

variable {H : α → GL (Ix n ι) K⟦X⟧} {a : Cyc → α}

lemma cyclic_or_eye [Nonempty Cyc] (hc : Cyclic H a) (s : PathTest K I α m)
    (hg : s.good (fun r => (H r).val) deg) (v : I → B)
    (hv : ∀ c, (v ᵥ* backward (H (chooseRay a s c))) emptyIx = 0) :
    v ⬝ᵥ (Osculation.lift (K := K) ∘ s.v) = 0 := by
  cases he : s.eye with
  | none =>
    simp only [chooseRay, he, Option.getD_none] at hv
    rw [hc v hv, zero_dotProduct]
  | some r =>
    have h := hv (Classical.ofNonempty)
    rw [chooseRay, he, Option.getD_some] at h
    rw [← one_mulVec (Osculation.lift (K := K) ∘ s.v), ← backward_forward (H r),
      ← mulVec_mulVec, dotProduct_mulVec]
    rw [dotProduct]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = emptyIx
    · rw [hi, h, zero_mul]
    rw [← RingHom.map_mulVec, (hg r he).2 i (Nat.pos_of_ne_zero
      (mt (deg_eq_zero _).mp hi)), map_zero, mul_zero]

variable [Fintype Test] [DecidableEq Test] [Fintype Cyc] [DecidableEq Cyc]

@[expose] public section

/-- Checkable form on the seed de Rham arc family:
direct sum of tensors, with auxiliary impulses. -/
structure Fits (hn : 1 ≤ n) (H : α → GL I K⟦X⟧) (a : Cyc → α)
    (s : Test → PathTest K I α m) (F : Frame src B)
    (P : Test × Cyc → Aux m → GL (W n) B) : Prop where
  degree : F.degree = fun j => deg j.1
  impulse : ∀ tc, Impulse hn (s tc.1).b (P tc)
  form : ∃ f : Test × Cyc → Matrix (Big n ι m) (Big n ι m) B,
    F.mat = blockDiagonal f ∧
    ∀ tc x y, f tc x y =
      backward (H (chooseRay a (s tc.1) tc.2)) (primary x) (primary y) *
      (tensorFamily (P tc)).val (aux x) (aux y)

end

variable {hn : 1 ≤ n} {s : Test → PathTest K (Ix n ι) α m}
variable {F : Frame (Src n ι m Test Cyc) B}
variable {P : Test × Cyc → Aux m → GL (W n) B}

lemma Fits.entry (h : Fits hn H a s F P)
    (i : I) (t : Test) (u : Vert m) (w : Big n ι m) (t' : Test) (c : Cyc) :
    ((sender hn : Matrix mid src B) * F.mat) (i,t,u) (w,t',c) =
      if t' = t then
        backward (H (chooseRay a (s t') c)) i (primary w) *
          amplitude hn (P (t',c)) u (aux w)
      else 0 := by
  obtain ⟨f, hf, eq⟩ := h.form
  rw [hf, sender_block, eq]
  rfl

variable {G : Frame (Mid n ι m Test) B}

/-- Each high-degree row of G-coordinates kills the
top line of every sending summand in test `t`. Contracting
that row by vertex weights consequently kills the top lines in
the main slot space. -/
lemma contracted_zero
    (h : Fits hn H a s F P) (arrow : F.Arrow G (sender hn))
    (j : mid) (hj : 0 < G.degree j) (t : Test) (c : Cyc) :
    ((fun i => ∑ u, G.coor j (i,t,u) * weight (s t).b u) ᵥ*
      backward (H (chooseRay a (s t) c))) emptyIx = 0 := by
  have kill := arrow (i := j) (j := (emptyIx,t,c)) (by
    rw [h.degree]
    dsimp only
    rw [deg_emptyIx]
    omega)
  rw [Frame.Twist, Matrix.mul_assoc, Matrix.mul_apply,
    Fintype.sum_prod_type] at kill
  simp_rw [Fintype.sum_prod_type_right] at kill
  simp only [h.entry, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at kill
  apply mul_right_cancel₀ (pow_ne_zero (m+1) pulse_ne)
  rw [zero_mul, ← kill, vecMul, dotProduct]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  rw [show primary (emptyIx : Big n ι m) = emptyIx from rfl,
    show aux (emptyIx : Big n ι m) = emptyIx from rfl,
    (h.impulse (t,c)).amplitude_empty]
  dsimp only
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma lift_input (s : PathTest K I α m) (u : Vert m) (i : I) :
    Osculation.lift (s.input u i) = weight s.b u * Osculation.lift (s.v i) := by
  simp [PathTest.input, cubeInput, weight, apply_ite Osculation.lift]

lemma high [Nonempty Cyc] (hc : Cyclic H a)
    (hg : ∀ t, (s t).good (fun r => (H r).val) deg)
    (h : Fits hn H a s F P) (arrow : F.Arrow G (sender hn))
    (v : mid → B) (eq : ∀ i t u, v (i,t,u) = Osculation.lift ((s t).input u i)) :
    G.Mem 0 v := by
  intro j hj
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [← cyclic_or_eye hc _ (hg t) _ (contracted_zero h arrow j hj t)]
  simp only [eq, lift_input, dotProduct, Finset.sum_mul, Function.comp_apply, mul_assoc]

/-- Test a linear equation on generating columns of degree ≤ d. -/
lemma low_test {R ι κ L : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype L]
    {F : Frame ι R} {G : Frame κ R} {M : Matrix κ ι R}
    (strict : Strict false F G M) {d : ℕ} {v : κ → R} (hv : G.Mem d v)
    (slot : L → κ) (w : L → R)
    (test : ∀ j, F.degree j ≤ d → ∑ l, w l * (M * F.mat) (slot l) j = 0) :
    ∑ l, w l * v (slot l) = 0 := by
  obtain ⟨c, hc, u, hu, eq⟩ := strict.mem_epi hv
  have he : c • v = (M * F.mat) *ᵥ (F.coor *ᵥ u) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, F.mat_mul_coor, Matrix.mul_one, eq]
  apply mul_left_cancel₀ hc
  rw [mul_zero]
  calc
    _ = ∑ l, w l * (c • v) (slot l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    _ = 0 := by
      rw [he]
      let x := F.coor *ᵥ u
      change ∑ l, w l * ((M * F.mat) *ᵥ x) (slot l) = _
      simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul]
      rcases le_or_gt (F.degree j) d with hj | hj
      · rw [test j hj, zero_mul]
      · rw [show x j = 0 from hu j hj, mul_zero]

lemma low (h : Fits hn H a s F P) (strict : Strict false F G (sender hn))
    (v : mid → B) (hv : G.Mem m v) (t : Test) :
    (s t).accept (fun r => (H r).val) deg (fun u i => v (i,t,u)) := by
  unfold PathTest.accept
  cases eye : (s t).eye with
  | none =>
    dsimp only
    funext i
    rw [Finset.sum_apply]
    refine low_test strict hv (fun u => (i,t,u)) (cubeRow _) ?_
    rintro ⟨w,t',c⟩ le
    rw [h.degree] at le
    change deg w ≤ m at le
    simp_rw [h.entry]
    by_cases ht : t' = t
    · subst t'
      simp only [ite_true]
      simp_rw [mul_left_comm (cubeRow _ _) (backward _ _ _)]
      obtain ⟨k, hk⟩ := exists_blank w le
      rw [← Finset.mul_sum, (h.impulse (t,c)).alternating _ k hk, mul_zero]
    simp [ht]
  | some r =>
    dsimp only
    intro i hi
    refine low_test strict hv (fun j => (j,t,fun _ => false))
      (((H r).val.map Osculation.lift) i) ?_
    rintro ⟨w,t',c⟩ le
    rw [h.degree] at le
    change deg w ≤ m at le
    rw [deg_split] at le
    simp_rw [h.entry]
    by_cases ht : t' = t
    · subst t'
      simp only [ite_true, ← mul_assoc]
      rw [← Finset.sum_mul, ← Matrix.mul_apply, chooseRay, eye,
        Option.getD_some, forward_backward, Matrix.one_apply_ne, zero_mul]
      intro he
      rw [he] at hi
      omega
    simp [ht]

/-- Under the stated pp operations (in de Rham coordinates),
the desired constraints on the final frame are automatic. -/
public theorem levels [Nonempty Cyc] (hc : Cyclic H a)
    {e : I → K⟦X⟧} {target : (I → ℂ) → Prop}
    (D : IntegralDiagram m (fun r => (H r).val) deg e target)
    {V : Type} [Fintype V] [DecidableEq V]
    {N : Matrix V I ℂ}
    {F : Frame (Src n ι m D.Slot Cyc) B}
    {G : Frame (Mid n ι m D.Slot) B}
    {L : Frame (I × D.Var) B}
    {Z : Frame V ℂ}
    {P : D.Slot × Cyc → Aux m → GL (W n) B}
    (fits : Fits hn H a D.screen F P)
    (send : Strict false F G (sender hn))
    (center : Strict true L G (relay B I D.M))
    (out : (L.map constantCoeff).Surj Z (readout D.mark N)) :
    Z.Mem 0 (N *ᵥ constant (Osculation.lift ∘ e)) ∧
      ∀ y, Z.Mem m y → ∃ x, target x ∧ N *ᵥ x = y := by
  constructor
  · obtain ⟨v, vm, eq⟩ := D.high_lift
    let u : I × D.Var → B := fun p => v p.2 p.1
    have top : L.Mem 0 u := by
      apply center.mem_mono
      apply high hc D.good fits send.1
      intro i t b
      exact congrFun ((relay_mulVec D.M u (t,b)).trans (eq t b)) i
    have img := arrow_mem out.1 (mem_map top constantCoeff)
    rw [readout_mulVec] at img
    rw [← vm]
    exact img
  intro y hy
  obtain ⟨v, hv, eq⟩ := surj_mem out hy
  obtain ⟨u, hu, rfl⟩ := lift_mem (F := L) (d := m) constantCoeff C (by simp) v hv
  rw [readout_mulVec] at eq
  let w (k : D.Var) (i : I) := u (i,k)
  refine ⟨constant (w D.mark), D.low w ?_, eq⟩
  intro t
  have h := low fits send _ (arrow_mem center.1 hu) t
  have hr : (fun b i => (relay B I D.M *ᵥ u) (i,t,b)) =
      fun b => ∑ k, D.M (t,b) k • w k :=
    funext fun b => relay_mulVec D.M u (t,b)
  rwa [← hr]

end OAI.NumberTheory.Transcendence.Schanuel.Flags
