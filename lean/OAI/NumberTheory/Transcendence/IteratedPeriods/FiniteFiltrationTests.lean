module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPairTests
public import OAI.NumberTheory.Transcendence.IteratedPeriods.JetFrames
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Arcs
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockDiagonal
import OAI.NumberTheory.Transcendence.Shared.FilterAverage
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Finite filtration tests

A residue constraint forced by a family of filtration tests holds for a exists_finiteTests subfamily.
Realizing the exists_finiteTests tests by transverse arcs gives a diagram of filtered frames with
prescribed residues and bounds on its filtration steps.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
open Schanuel.Osculation Schanuel.Specialization Schanuel.Flags
open PowerSeries Matrix

local notation "B" => PowerSeries ℂ
local notation "castB" => Int.castRingHom B

variable {e I σ : Type} [Fintype e] [Fintype I] [DecidableEq I]

/-! ## Compactness

The subspaces of possible residue outputs after exists_finiteTests sets of tests
have one of minimal dimension; there is then no further drop upon
adding more (finitely many) tests. Nor once we impose all tests, by
averaging the partial solutionSpace realizing any such output.
-/

namespace FilteredTests

section
open Filter
variable {α : Type} (F : Filter α) [F.NeBot]

def coefficientAverage : (α → B) →ₗ[B] B where
  toFun x := PowerSeries.mk fun j => filterAverage F ℂ (fun i => coeff j (x i))
  map_add' x y := by
    ext j
    simp only [coeff_mk, map_add, Pi.add_apply]
    rw [← map_add]
    rfl
  map_smul' b x := by
    ext j
    simp only [RingHom.id_apply, coeff_mk, Pi.smul_apply, smul_eq_mul, coeff_mul]
    simp_rw [← smul_eq_mul (α := ℂ), ← map_smul]
    rw [← map_sum]
    congr 1; ext; simp

lemma coefficientAverage_eq_zero (x : α → B) (h : ∀ᶠ i in F, x i = 0) :
    coefficientAverage F x = 0 :=
  (forall_coeff_eq_zero _).mp fun j => by
    show coeff j (PowerSeries.mk (fun k => filterAverage F ℂ (fun i => coeff k (x i)))) = _
    rw [coeff_mk]
    apply filterAverage_eq; exact h.mono fun i e => by rw [e,map_zero]

lemma constantCoeff_coefficientAverage (x : α → B) (y) (h : ∀ᶠ i in F, constantCoeff (x i) = y) :
    constantCoeff (coefficientAverage F x) = y := by
  show constantCoeff (PowerSeries.mk (fun k => filterAverage F ℂ (fun i => coeff k (x i)))) = _
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simpa using filterAverage_eq F ℂ h

lemma place_coefficientAverage_mem_dualFiltration (b : FilteredTests e I) (G : Frame I B) (q : ℕ) (W)
    (t : α → σ → e → B)
    (h : ∀ᶠ i in F, b.place (t i) W ∈ dualFiltration G q) :
    b.place (fun v j => coefficientAverage F (fun i => t i v j)) W ∈ dualFiltration G q := by
  intro r hr
  suffices ∀ (t₀ : σ → e → B),
      (b.place t₀ W ᵥ* G.mat) r =
        ∑ v ∈ W.support, ∑ j, ((W v).val.map castB * G.mat) j r • t₀ v j by
    rw [this]
    simp_rw [← map_smul, ← map_sum]
    apply coefficientAverage_eq_zero
    filter_upwards [h] with i hi
    simpa using (this (t i)).symm.trans (hi r hr)
  intro t₀
  rw [place_sum, Finsupp.sum, Matrix.sum_vecMul, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro v _
  rw [vecMul_vecMul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

end

open Filter

def constantCoefficientAt (v : σ) :
    (σ → e → B) →ₛₗ[constantCoeff (R := ℂ)] (e → ℂ) where
  toFun t := constant (t v)
  map_add' _ _ := by funext; simp [constant]
  map_smul' _ _ := by funext; simp [constant]

structure Test (b : FilteredTests e I) (p : ℕ) (u : σ → e → B) where
  frame : Frame I B
  mem : frame ∈ b.frames
  W : σ →₀ b.wirings
  input : b.place u W ∈ dualFiltration frame p

variable {b : FilteredTests e I} {p : ℕ} {u : σ → e → B}

def solutionSpace (q : ℕ) (F : Finset (b.Test p u)) :
    Submodule B (σ → e → B) :=
  ⨅ a ∈ F, (dualFiltration a.frame q).comap (b.placed a.W)

lemma mem_solutionSpace (q : ℕ) (F : Finset (b.Test p u)) (t) :
    t ∈ solutionSpace q F ↔ ∀ a ∈ F, b.place t a.W ∈ dualFiltration a.frame q := by
  simp only [solutionSpace, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

lemma exists_finiteTests (q : ℕ) (v : σ) (goal : (e → ℂ) → Prop)
    (hit : ∀ t, b.Passes p q u t → goal (constant (t v))) :
    ∃ F : Finset (b.Test p u), ∀ t, (∀ a ∈ F, b.place t a.W ∈ dualFiltration a.frame q) →
      goal (constant (t v)) := by
  classical
  have : RingHomSurjective (constantCoeff (R := ℂ)) := ⟨fun x => ⟨C x, constantCoeff_C x⟩⟩
  let P (F : Finset (b.Test p u)) := (solutionSpace q F).map (constantCoefficientAt v)
  obtain ⟨F,-,minimal⟩ := (measure (fun F => Module.finrank ℂ (P F))).wf.has_min
    Set.univ Set.univ_nonempty
  use F
  intro t ht
  have y : constant (t v) ∈ P F :=
    Submodule.mem_map.mpr ⟨t,(mem_solutionSpace ..).mpr ht,rfl⟩
  have choice (G) : constant (t v) ∈ P G := by
    have anti : Antitone P := by
      intro f g h
      apply Submodule.map_mono
      intro t
      rw [mem_solutionSpace, mem_solutionSpace]
      exact fun a i hi => a i (h hi)
    apply anti (Finset.subset_union_right (s₁ := F))
    rwa [Submodule.eq_of_le_of_finrank_le (anti Finset.subset_union_left)
      (le_of_not_gt (minimal _ (Set.mem_univ _)))]
  choose w hw rw' using fun G => Submodule.mem_map.mp (choice G)
  let t' (z : σ) (j : e) := coefficientAverage atTop (fun G => w G z j)
  have e : constant (t' v) = constant (t v) :=
    funext fun j => constantCoeff_coefficientAverage _ _ _ (Eventually.of_forall fun G => congrFun (rw' G) j)
  rw [← e]
  apply hit
  intro H m W h
  let a : b.Test p u := ⟨H,m,W,h⟩
  exact place_coefficientAverage_mem_dualFiltration _ _ _ _ _ w ((eventually_finset_mem_atTop a).mono
    fun G ha => (mem_solutionSpace ..).mp (hw G) a ha)

end FilteredTests

/-! ## Finite program -/

open Groups

@[expose] public section

/-- A exists_finiteTests array of tests and wirings. -/
structure FiltrationProgram (b : FilteredTests e I) where
  /-- Test index -/
  D : FI
  /-- Variable index -/
  V : FI
  mark : V
  frame : D → Frame I B
  mem : ∀ d, frame d ∈ b.frames
  parts : D → V → b.wirings

def slice {R V : Type} (t : e × V → R) (v : V) (i : e) : R := t (i,v)

namespace FiltrationProgram

variable {b : FilteredTests e I} (P : FiltrationProgram b)

def run (d : P.D) (t : e × P.V → B) : I → B :=
  ∑ v : P.V, slice t v ᵥ* (P.parts d v).val.map castB

def MeetsFiltration (q : ℕ) (t : e × P.V → B) : Prop :=
  ∀ d, P.run d t ∈ dualFiltration (P.frame d) q

def HasInjectiveTests [DecidableEq e] : Prop :=
  ∀ v : P.V, ∃ (d : P.D) (S : Matrix I e ℤ),
    (P.parts d v).val * S = 1 ∧ ∀ v', v' ≠ v → (P.parts d v').val = 0

def out (t : e × P.V → B) : e → ℂ := constant (slice t P.mark)

/-- Finite specification for generating a diagram. The program has
a witness at dualFiltration p realizing the target, controls at dualFiltration q, and
squeezes one higher than p to zero (at residue on marked variable). -/
structure RealizesTarget [DecidableEq e] (p q : ℕ) (target : e → ℂ)
    (J : Submodule ℂ (e → ℂ)) : Prop where
  cover : P.HasInjectiveTests
  witness : ∃ t, P.MeetsFiltration p t ∧ P.out t = target
  zero : ∀ t, P.MeetsFiltration (p+1) t → P.out t = 0
  hit : ∀ t, P.MeetsFiltration q t → P.out t ∈ J

end FiltrationProgram

end -- public

public theorem FilteredTests.ControlsResidues.exists_finiteProgram [DecidableEq e] {b : FilteredTests e I}
    {p q : ℕ} {u : σ → e → B} {mark : σ} {J : Submodule ℂ (e → ℂ)}
    (E : b.ControlsResidues p q u mark J) :
    ∃ P : FiltrationProgram b, P.RealizesTarget p q (constant (u mark)) J := by
  classical
  obtain ⟨F₀,h₀⟩ := FilteredTests.exists_finiteTests _ mark (· = 0) E.zero_residue
  obtain ⟨F₁,h₁⟩ := FilteredTests.exists_finiteTests _ mark (· ∈ J) E.residue_mem
  let F := F₀ ∪ F₁
  let S := insert mark (F.biUnion fun a => a.W.support)
  have hm : mark ∈ S := Finset.mem_insert_self ..
  obtain ⟨G,m,M,R,hR,cin⟩ := E.injectiveTest
  -- Add one cover test per variable, without introducing more variables
  let cv (v : S) : b.Test p u :=
    ⟨G,m,.single v.val M,by rw [FilteredTests.place_single]; exact cin _⟩
  let a : F ⊕ S → b.Test p u := Sum.elim Subtype.val cv
  have supports (d) : (a d).W.support ⊆ S := by
    rcases d with d|v
    · exact fun _ h => Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨d.val,d.property,h⟩)
    · exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr v.property)
  let P : FiltrationProgram b :=
    { D := FI.of (F ⊕ S)
      V := FI.of S
      mark := ⟨mark,hm⟩
      frame := fun d => (a d).frame
      mem := fun d => (a d).mem
      parts := fun d v => (a d).W v.val }
  let restrict (t : σ → e → B) (i : e × P.V) := t i.2.val i.1
  have surj : Function.Surjective restrict := by
    intro t
    refine ⟨fun v => if h : v ∈ S then slice t ⟨v,h⟩ else 0, ?_⟩
    funext ⟨i,v⟩
    dsimp only [restrict]
    rw [dite_eq_left v.property]
    rfl
  have run (t d) : b.place t (a d).W = P.run d (restrict t) := by
    rw [FilteredTests.place_sum, Finsupp.sum_of_support_subset _ (supports d) _ (by simp),
      ← Finset.sum_coe_sort]
    rfl
  have pass (r t) (h : P.MeetsFiltration r (restrict t)) (z) (hz : z ∈ F) :
      b.place t z.W ∈ dualFiltration z.frame r := by
    let d : P.D := Sum.inl ⟨z,hz⟩
    change b.place t (a d).W ∈ _
    rw [run]
    exact h d
  refine ⟨P, ?_, ⟨restrict u, fun d => ?_, rfl⟩, ?_, ?_⟩
  · intro v
    have wire (w : P.V) : P.parts (Sum.inr v) w = Finsupp.single v.val M w.val := rfl
    refine ⟨Sum.inr v, R, by rw [wire, Finsupp.single_eq_same, hR], fun w ne => ?_⟩
    rw [wire, Finsupp.single_eq_of_ne (Subtype.val_injective.ne ne)]
    rfl
  · rw [← run]; exact (a d).input
  · rintro t h
    obtain ⟨t,rfl⟩ := surj t
    exact h₀ t fun _ hz => pass _ t h _ (Finset.mem_union_left _ hz)
  · rintro t h
    obtain ⟨t,rfl⟩ := surj t
    exact h₁ t fun _ hz => pass _ t h _ (Finset.mem_union_right _ hz)

@[expose] public section

/-! ## Wiring in blocks -/

namespace FiltrationProgram

variable {b : FilteredTests e I} (P : FiltrationProgram b)

def wire : Matrix (e × P.V) (I × P.D) ℤ :=
  of fun i j => (P.parts j.2 i.2).val i.1 j.1

omit [Fintype e] in
lemma wire_hasRightInverse [DecidableEq e] (h : P.HasInjectiveTests) :
    ∃ S : Matrix (I × P.D) (e × P.V) ℤ, P.wire * S = 1 := by
  choose d S split off using h
  refine ⟨of fun i j => if i.2 = d j.2 then S j.2 i.1 j.1 else 0, ?_⟩
  ext ⟨i,v⟩ ⟨j,w⟩
  simp [Matrix.mul_apply, wire, Fintype.sum_prod_type]
  change ((P.parts (d w) v).val * S w) i j = _
  by_cases hv : v = w
  · rw [hv,split]; simp [Matrix.one_apply]
  · rw [off _ _ hv]; simp [hv]

lemma vecMul_wire_component (d : P.D) (t : e × P.V → B) :
    slice (t ᵥ* P.wire.map castB) d = P.run d t := by
  funext i
  simp [slice, vecMul, dotProduct, wire, Fintype.sum_prod_type_right, run, Finset.sum_apply]

variable {R : Type*} [CommRing R]
local notation "icast" => Int.castRingHom R

lemma wire_intertwines {E : Matrix e e R} {H : P.D → Matrix I I R}
    (h : ∀ d, b.Intertwines E (H d)) :
    blockDiagonal (fun _ => E) * P.wire.map icast =
      P.wire.map icast * blockDiagonal H := by
  ext ⟨i,v⟩ ⟨j,d⟩
  simpa [wire, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply] using
    congrArg (· i j) (h d _ (P.parts d v).property)

variable {n : Type}

def pin (i : Matrix e n ℤ) : Matrix (e × P.V) n ℤ :=
  of fun j a => if j.2 = P.mark then i j.1 a else 0

lemma constant_vecMul_pin (i : Matrix e n ℤ) (v : e × P.V → ℂ) :
    v ᵥ* (P.pin i).map (Int.castRingHom ℂ) =
      slice v P.mark ᵥ* i.map (Int.castRingHom ℂ) := by
  funext a
  simp [vecMul, dotProduct, pin, Fintype.sum_prod_type, slice, apply_ite Int.cast]

lemma pin_hasLeftInverse [DecidableEq n] {i : Matrix e n ℤ}
    (h : ∃ Q : Matrix n e R, Q * i.map icast = 1) :
    ∃ Q : Matrix n (e × P.V) R, Q * (P.pin i).map icast = 1 := by
  obtain ⟨Q,h⟩ := h
  refine ⟨of fun a j => Q a j.1, ?_⟩
  ext a b
  simpa [Matrix.mul_apply, pin, Fintype.sum_prod_type, apply_ite Int.cast] using
    congrArg (· a b) h

lemma pin_intertwines [Fintype n] {i : Matrix e n ℤ}
    {E : Matrix e e R} {S : Matrix n n R}
    (h : E * i.map icast = i.map icast * S) :
    blockDiagonal (fun _ => E) * (P.pin i).map icast = (P.pin i).map icast * S := by
  ext ⟨j,v⟩ a
  simp [Matrix.mul_apply, pin, Fintype.sum_prod_type, blockDiagonal_apply]
  by_cases eq : v = P.mark
  · simpa [Matrix.mul_apply, eq] using congrArg (· j a) h
  · simp [eq]

end FiltrationProgram

/-! ## Arc sums -/

section

variable {D : Type} [Fintype D] [DecidableEq D]

def directSumFrame {R : Type*} [CommRing R] (F : D → Frame I R) : Frame (I × D) R :=
  ⟨fun j => (F j.2).degree j.1, glBlockDiagonal (fun d => (F d).basis)⟩

lemma dualFiltration_directSum {R : Type} [CommRing R] (F : D → Frame I R) (p v) :
    v ∈ dualFiltration (directSumFrame F) p ↔ ∀ d, slice v d ∈ dualFiltration (F d) p := by
  have coord (i d) :
      (v ᵥ* (directSumFrame F).mat) (i,d) = (slice v d ᵥ* (F d).mat) i :=
    vecMul_blockDiagonal v (fun d => (F d).mat) i d
  exact ⟨fun h d i hi => (coord ..).symm.trans (h _ hi),
    fun h _ hi => (coord ..).trans (h _ _ hi)⟩

lemma trans_directSumFrame {F : D → Frame I B} (h : ∀ d, Schanuel.Flags.trans (F d)) :
    Schanuel.Flags.trans (directSumFrame F) := by
  intro ⟨i,d⟩ ⟨j,s⟩ hij
  change (blockDiagonal (fun d => (F d).coor) *
    (blockDiagonal (fun d => (F d).mat)).map (PowerSeries.derivative (R := ℂ))) _ _ = _
  rw [blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul, blockDiagonal_apply]
  by_cases g : d = s
  · subst s
    rw [ite_eq_left rfl]
    exact h d (i := i) (j := j) hij
  · exact ite_eq_right g

def directSumArc (A : D → Arc I) : Arc (I × D) where
  degree j := (A j.2).degree j.1
  basis z := glBlockDiagonal (fun d => (A d).basis z)

lemma directSumArc_mat (A : D → Arc I) (z) :
    (directSumArc A).mat z = blockDiagonal (fun d => (A d).mat z) := rfl

variable {A : D → Arc I}
open scoped Matrix.Norms.Operator

lemma hol_directSumArc (h : ∀ d, (A d).Hol) : (directSumArc A).Hol := by
  rw [Arc.Hol, analyticAt_op_iff]
  intro i j
  simp only [directSumArc_mat, blockDiagonal_apply]
  by_cases e : i.2 = j.2
  · simp only [ite_eq_left e]
    exact (arc_mat (h _)).op_apply _ _
  · simp only [ite_eq_right e]
    exact analyticAt_const

lemma taylorFrame_directSum (h : ∀ d, (A d).Hol) :
    taylorFrame (hol_directSumArc h) = directSumFrame (fun d => taylorFrame (h d)) := by
  refine Frame.ext rfl (Units.ext ?_)
  change taylorMatrix (directSumArc A).mat = blockDiagonal (fun d => taylorMatrix (A d).mat)
  ext ⟨i,d⟩ ⟨j,s⟩
  by_cases e : d = s
  · simp [taylorMatrix_apply, directSumArc_mat, blockDiagonal_apply, e]
  · simp [taylorMatrix_apply, directSumArc_mat, blockDiagonal_apply, e, taylorSeries_const]

lemma transverse_directSumArc (h : ∀ d, (A d).Transverse) :
    (directSumArc A).Transverse := by
  rw [← trans_iff (hol_directSumArc fun d => (h d).1), taylorFrame_directSum fun d => (h d).1]
  exact trans_directSumFrame fun d => (trans_iff _).mpr (h d)

end

/-! ## Strictness on row steps

Dualizing PathGen.Pivot.
-/

section

variable {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type*} [CommRing R] {F : Frame n R} {G : Frame I R} {M : Matrix I n R}
variable {p : ℕ} {v : I → R}

lemma vecMul_mem_dualFiltration (h : F.Arrow G M) (hv : v ∈ dualFiltration G p) : v ᵥ* M ∈ dualFiltration F p := by
  intro j hj
  rw [vecMul_vecMul,
    show M * F.mat = G.mat * F.Twist G M by
      rw [Frame.Twist, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        G.mat_mul_coor, Matrix.one_mul],
    ← vecMul_vecMul]
  apply Finset.sum_eq_zero
  intro i _
  change (v ᵥ* G.mat) i * F.Twist G M i j = 0
  by_cases hi : G.degree i < p
  · rw [hv i hi, zero_mul]
  · rw [h (i := i) (j := j) (by dsimp only; omega), mul_zero]

lemma dualFiltration_iff_of_strictSurj [IsDomain R] (h : Strict false F G M) :
    v ∈ dualFiltration G p ↔ v ᵥ* M ∈ dualFiltration F p := by
  refine ⟨vecMul_mem_dualFiltration h.1, fun hv => ?_⟩
  obtain ⟨-,c,hc,Q,hQ,split⟩ := h
  rw [ite_eq_right (by decide)] at split
  have := vecMul_mem_dualFiltration hQ hv
  rw [vecMul_vecMul, split, vecMul_smul, vecMul_one] at this
  exact mem_dualFiltration_of_smul_mem hc this

lemma exists_lift_mem_dualFiltration (h : F.Inj G M) {v : n → R} (hv : v ∈ dualFiltration F p) :
    ∃ w ∈ dualFiltration G p, w ᵥ* M = v := by
  obtain ⟨-,Q,hQ,split⟩ := h
  refine ⟨_,vecMul_mem_dualFiltration hQ hv,?_⟩
  rw [vecMul_vecMul, split, vecMul_one]

lemma map_mem_dualFiltration {S : Type*} [CommRing S] (f : R →+* S) (hv : v ∈ dualFiltration G p) :
    f ∘ v ∈ dualFiltration (G.map f) p := by
  intro i hi
  rw [Frame.mat_map, ← RingHom.map_vecMul, hv i hi, map_zero]

lemma exists_map_eq_of_mem_dualFiltration {S : Type*} [CommRing S] (f : R →+* S)
    (g : S →+* R) (split : ∀ x, f (g x) = x)
    {v : I → S} (hv : v ∈ dualFiltration (G.map f) p) :
    ∃ w ∈ dualFiltration G p, f ∘ w = v := by
  let x := g ∘ (v ᵥ* (G.map f).mat)
  refine ⟨x ᵥ* G.coor, ?_, ?_⟩
  · intro i hi
    rw [vecMul_vecMul, G.coor_mul_mat, vecMul_one]
    exact (congrArg g (hv i hi)).trans (map_zero g)
  · funext i
    have e : f ∘ x = v ᵥ* (G.map f).mat := funext fun _ => split _
    rw [Function.comp_apply, RingHom.map_vecMul, e, ← Frame.coor_map,
        vecMul_vecMul, Frame.mat_mul_coor, vecMul_one]

lemma exists_frame_inj {M : Matrix I n ℂ}
    (mono : ∃ Q : Matrix n I ℂ, Q * M = 1)
    (G : Frame I ℂ) :
    ∃ F, Frame.Inj F G M := by
  have total (x y : ℂ) : x ∣ y ∨ y ∣ x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact .inl ((isUnit_iff_ne_zero.mpr hx).dvd)
  obtain ⟨F,h,c,hc,Q,hQ,split⟩ := exists_strict_mono total mono G
  refine ⟨F,h,c⁻¹ • Q,arrow_smul hQ _,?_⟩
  rw [ite_eq_left rfl] at split
  rw [Matrix.smul_mul, split, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma coor_mem_dualFiltration {i} (hi : p ≤ F.degree i) : F.coor i ∈ dualFiltration F p := by
  intro j hj
  change (F.coor * F.mat) i j = 0
  rw [F.coor_mul_mat, Matrix.one_apply_ne]
  rintro rfl; omega

lemma jetAdaptedFrame_of_dualFiltration {m p : ℕ} {v : n → ℂ} {J : Submodule ℂ (n → ℂ)} {F : Frame n ℂ}
    (hp : m ≤ p) (top : v ∈ dualFiltration F p) (cap : ∀ w ∈ dualFiltration F (p+1), w = 0)
    (low : ∀ w ∈ dualFiltration F (p-m), w ∈ J) :
    JetAdaptedFrame m v J F := by
  refine ⟨p, hp, ?_, top, fun i h => low _ (coor_mem_dualFiltration (by omega))⟩
  intro i
  by_contra! e
  have nz : (F.coor i ᵥ* F.mat) i = 1 := by
    change (F.coor * F.mat) i i = _
    rw [F.coor_mul_mat, Matrix.one_apply_eq]
  rw [cap _ (coor_mem_dualFiltration e), zero_vecMul] at nz
  exact zero_ne_one nz

end

/-! ## Running the program

Suppose each formal test frame comes from a transverse arc.
The total wiring gives the quotient map from the sum of these arcs.
Then inject into the marked variable copy via the given map i.
`HasInjectiveTests.exists_arcQuotient` gives a frame induced at center by i; an element is
in a row dualFiltration iff it can be written as (residue output on marked
variable restricted along i) of a solution at the same dualFiltration. A win
therefore gives a hit.
-/

namespace FiltrationProgram
local notation "icast" => Int.castRingHom ℂ

variable [DecidableEq e] {n : Type} [Fintype n] [DecidableEq n]
variable {b : FilteredTests e I} {P : FiltrationProgram b}

lemma HasInjectiveTests.exists_arcQuotient (h : P.HasInjectiveTests)
    (A : P.D → Arc I) (tr : ∀ d, (A d).Transverse)
    (tf : ∀ d, taylorFrame (tr d).1 = P.frame d)
    (i : Matrix e n ℤ) (mono : ∃ Q : Matrix n e ℂ, Q * i.map icast = 1) :
    ∃ (Z : Arc (e × P.V)) (F : Frame n ℂ), Z.Transverse ∧
      (directSumArc A).Surj Z (P.wire.map icast) ∧
      F.Inj (Z.atPt 0) ((P.pin i).map icast) ∧
      ∀ p v, v ∈ dualFiltration F p ↔ ∃ t, P.MeetsFiltration p t ∧ P.out t ᵥ* i.map icast = v := by
  have epi : ∃ S : Matrix (I × P.D) (e × P.V) ℂ, P.wire.map icast * S = 1 := by
    obtain ⟨S,hS⟩ := P.wire_hasRightInverse h
    exact ⟨S.map icast, by rw [← Matrix.map_mul, hS]; simp⟩
  obtain ⟨Z,tZ,sur,strict⟩ := quotient_arc (transverse_directSumArc tr) epi
  rw [taylorFrame_directSum (fun d => (tr d).1), funext tf,
    show (P.wire.map icast).map C = P.wire.map castB by ext; simp] at strict
  obtain ⟨F,inj⟩ := exists_frame_inj (P.pin_hasLeftInverse mono) (Z.atPt 0)
  refine ⟨Z,F,tZ,sur,inj, fun p v => ?_⟩
  have realize (t) : t ∈ dualFiltration (taylorFrame tZ.1) p ↔ P.MeetsFiltration p t := by
    rw [dualFiltration_iff_of_strictSurj strict, dualFiltration_directSum]; simp only [vecMul_wire_component, MeetsFiltration]
  rw [← taylorFrame_center tZ.1] at inj
  constructor
  · intro hv
    obtain ⟨w,hw,eq⟩ := exists_lift_mem_dualFiltration inj hv
    obtain ⟨t,ht,rfl⟩ := exists_map_eq_of_mem_dualFiltration (G := taylorFrame tZ.1) constantCoeff C constantCoeff_C hw
    rw [constant_vecMul_pin] at eq
    exact ⟨t,(realize t).mp ht,eq⟩
  · rintro ⟨t,ht,rfl⟩
    have := vecMul_mem_dualFiltration inj.1 (map_mem_dualFiltration (G := taylorFrame tZ.1) constantCoeff ((realize t).mpr ht))
    rw [constant_vecMul_pin] at this
    exact this

/-- Executing the winning program on arcs gives the active-flag diagram.
Specialize then restrict. -/
theorem RealizesTarget.exists_arcDiagram {p q m : ℕ} {target : e → ℂ}
    {J' : Submodule ℂ (e → ℂ)} (h : P.RealizesTarget p q target J') (pq : p = q + m)
    (A : P.D → Arc I) (tr : ∀ d, (A d).Transverse)
    (tf : ∀ d, taylorFrame (tr d).1 = P.frame d)
    (i : Matrix e n ℤ) (mono : ∃ Q : Matrix n e ℂ, Q * i.map icast = 1)
    {v : n → ℂ} {J : Submodule ℂ (n → ℂ)}
    {s : ℂ} (ns : s ≠ 0) (tar : target ᵥ* i.map icast = s • v)
    (aim : ∀ w ∈ J', w ᵥ* i.map icast ∈ J) :
    ∃ (Z : Arc (e × P.V)) (F : Frame n ℂ), Z.Transverse ∧
      (directSumArc A).Surj Z (P.wire.map icast) ∧
      F.Inj (Z.atPt 0) ((P.pin i).map icast) ∧ JetAdaptedFrame m v J F := by
  obtain ⟨Z,F,tz,sur,inj,go⟩ := HasInjectiveTests.exists_arcQuotient h.cover A tr tf i mono
  refine ⟨Z,F,tz,sur,inj,jetAdaptedFrame_of_dualFiltration (show m ≤ p by omega) ?_ ?_ ?_⟩
  · obtain ⟨t,ht,val⟩ := h.witness
    exact mem_dualFiltration_of_smul_mem ns ((go _ _).mpr ⟨t,ht, by rw [val, tar]⟩)
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := (go _ _).mp hw
    rw [h.zero _ ht, zero_vecMul]
  · intro w hw
    rw [show p-m = q by omega] at hw
    obtain ⟨t,ht,rfl⟩ := (go _ _).mp hw
    exact aim _ (h.hit _ ht)

omit [Fintype e] in
lemma HasInjectiveTests.nonempty (h : P.HasInjectiveTests) : Nonempty P.D :=
  (h P.mark).nonempty

end FiltrationProgram

end -- public

end OAI.NumberTheory.Transcendence.IteratedPeriods
