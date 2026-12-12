module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Clock
public import OAI.NumberTheory.Transcendence.CurvePeriods.Armory.Defs
import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockDiagonal

/-!
# Position commands and affine formulas

For an arm and a high place, we program arbitrary pure phase
translations in the position group. Crucially the word in elementary
commands is **fixed**, while the displacement varies and may be
controlled by another register (the carrier). The elementary
commands are exact unit/column commands and loop commands. Among
these only unit commands need to be controlled.

We also set up the affine substitution formulas (for future use on
the joint clocks), giving the representation in which phase
translations implement scalar-clock shifts possibly depending
on slow variables.

Paper 6 §i19–21.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map

/-! ## Affine action on clocks

For admissible positions

```
         [ I   B ]         [ s ]
   lin = [ 0   D ]   off = [ a ]
```

we have an action fixing outer covectors `η`. Writing covectors
as columns explicitly, it sends

* slow variables `y` to `Dᵀ y + Bᵀ η`
* scalar variables `z` to `z + aᵀ y + sᵀ η`.

We give the linear parts and offsets of this right action.
-/

namespace Position

variable {I d C : Type} [Fintype d] [DecidableEq d]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (p : Panel d C R)

def block [DecidableEq C] : Matrix (C ⊕ d) (C ⊕ d) R :=
  fromBlocks 1 p.off.toRows₂ᵀ 0 p.lin.val.toBlocks₂₂ᵀ

def delta : Matrix (C ⊕ d) d R :=
  fromRows p.off.toRows₁ᵀ p.lin.val.toBlocks₁₂ᵀ

def L (I : Type) [DecidableEq I] [DecidableEq C] :
    Matrix (Clock.Alphabet I C d) (Clock.Alphabet I C d) R :=
  blockDiagonal fun _ => p.block

def drift (η : Matrix d I R) : Clock.Alphabet I C d → R :=
  fun x => (p.delta * η) x.1 x.2

variable {p}

theorem L_upper [DecidableEq I] [DecidableEq C] (p : Panel d C R) :
    Clock.Upper (p.L I) := Clock.Upper.of_blocks _ _

omit [Fintype d] [DecidableEq d] in
private theorem toRows₁_zero : (0 : Matrix (d ⊕ d) C R).toRows₁ = 0 := rfl
omit [Fintype d] [DecidableEq d] in
private theorem toRows₂_zero : (0 : Matrix (d ⊕ d) C R).toRows₂ = 0 := rfl
attribute [local simp] toRows₁_zero toRows₂_zero toBlocks₁₂_one toBlocks₂₂_one

@[simp] theorem block_one [DecidableEq C] :
    (1 : Panel d C R).block = 1 := by simp [block]
@[simp] theorem delta_one : (1 : Panel d C R).delta = 0 := by simp [delta]

@[simp] theorem L_one [DecidableEq I] [DecidableEq C] : (1 : Panel d C R).L I = 1 := by
  simp only [L, block_one]; exact blockDiagonal_one

@[simp] theorem drift_one (η : Matrix d I R) : (1 : Panel d C R).drift η = 0 := by
  funext; simp [drift]

variable (q : Panel d C R)

theorem off_mul' (hp : p.Admissible) :
    (p * q).off = fromRows
      (p.off.toRows₁ + (q.off.toRows₁ + p.lin.val.toBlocks₁₂ * q.off.toRows₂))
      (p.off.toRows₂ + p.lin.val.toBlocks₂₂ * q.off.toRows₂) := by
  rw [off_mul, ← add_fromRows, fromRows_toRows]
  conv_lhs => rw [hp.lin_eq, ← fromRows_toRows q.off, fromBlocks_mul_fromRows]
  simp

section
variable [Fintype C] [DecidableEq C]

theorem block_mul (hp : p.Admissible) : (p * q).block = q.block * p.block := by
  unfold block
  rw [off_mul' q hp]
  simp [fromBlocks_multiply, toBlocks₂₂_mul, hp.zero]

theorem delta_mul (hp : p.Admissible) : (p * q).delta = q.block * p.delta + q.delta := by
  unfold delta block
  rw [off_mul' q hp]
  simp [fromBlocks_mul_fromRows, toBlocks₁₂_mul, hp.one]
  ext (x | x) y <;> simp [add_comm, add_left_comm, add_assoc]

variable [Fintype I] [DecidableEq I]

theorem L_mul (hp : p.Admissible) :
    (p * q).L I = q.L I * p.L I := by
  simp only [L, block_mul q hp, ← blockDiagonal_mul]

theorem drift_mul (hp : p.Admissible) (η : Matrix d I R) :
    (p * q).drift η = q.L I *ᵥ p.drift η + q.drift η := by
  funext ⟨x, i⟩
  rw [Pi.add_apply, L, mulVec_blockDiagonal, drift, delta_mul q hp,
    Matrix.add_mul, Matrix.mul_assoc]
  rfl

end

variable (f : R →+* S)

theorem map_block [DecidableEq C] :
    q.block.map f = (map f q).block := by
  rw [block, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  rfl

theorem map_delta : q.delta.map f = (map f q).delta := by
  rw [delta, fromRows_map]
  rfl

theorem map_L [DecidableEq C] [DecidableEq I] :
    (q.L I).map f = (map f q).L I := by
  simp only [L, blockDiagonal_map _ f (map_zero _), map_block]

theorem map_drift (η : Matrix d I R) :
    f ∘ q.drift η = (map f q).drift (η.map f) := by
  unfold drift
  rw [← map_delta, ← Matrix.map_mul]
  rfl

@[simp] theorem block_central [DecidableEq C] (x : Matrix d C R) :
    (central x).block = 1 := by simp [block]

@[simp] theorem delta_central (x : Matrix d C R) :
    (central x).delta = fromRows xᵀ 0 := by simp [delta]

@[simp] theorem L_central [DecidableEq C] [DecidableEq I] (x : Matrix d C R) :
    (central x).L I = 1 := by
  simp only [L, block_central]; exact blockDiagonal_one

theorem drift_central (x : Matrix d C R) (η : Matrix d I R) :
    (central x).drift η = fun y => fromRows (xᵀ * η) (0 : Matrix d I R) y.1 y.2 := by
  unfold drift
  rw [delta_central, fromRows_mul, Matrix.zero_mul]

@[simp] theorem delta_yStep (g : GL d R) :
    (yStep C g).delta = 0 := by simp [delta]

@[simp] theorem drift_yStep (g : GL d R) (η : Matrix d I R) :
    (yStep C g).drift η = 0 := by funext; simp [drift]

theorem block_yStep [DecidableEq C] (g : GL d R) :
    (yStep C g).block = fromBlocks 1 0 0 g.valᵀ := by simp [block]

theorem L_yStep [DecidableEq C] [DecidableEq I] (g : GL d R) :
    (yStep C g).L I = Clock.yMat C (fun _ => g.valᵀ) := by
  simp [L, Clock.yMat_eq, block_yStep]

end Position

/-! ## Commands -/

open NumberField Position

abbrev Phase (d C : Type) := Matrix (d ⊕ d) C ℤ

variable {K d C : Type} [Field K] [Fintype d] [DecidableEq d]
variable (A : Arm K d) (v : InfinitePlace K)

/-- Command for which we will have an exact gate. -/
inductive Simple where
  | col (z : ℤ)
  | row (a : d → ℤ) (ha : a ∈ A.units) (i : d ⊕ d) (k : ℤ)

inductive Cmd where
  | plain (cmd : Simple A)
  | loop (g : GL d ℤ) (hg : g.val ∈ A.loop v)

variable {A v}

def Simple.step (cmd : Simple A) (x : Phase d C) : Panel d C ℤ :=
  match cmd with
  | .col z => column d C z
  | .row a _ i k => yShift (vecMulVec (k • a) (x i))

def Cmd.step (cmd : Cmd A v) (x : Phase d C) : Panel d C ℤ :=
  match cmd with
  | .plain cmd => cmd.step x
  | .loop g _ => yStep C g

namespace Simple

theorem admissible (cmd : Simple A) (x : Phase d C) : (cmd.step x).Admissible := by
  cases cmd
  · exact admissible_column _
  · exact admissible_shift _

/-- Required horizon, also at least one. -/
def bound : Simple A → ℕ
  | .col z => z.natAbs + 1
  | .row a _ _ k => (Finset.univ.sup fun j => ((k • a) j).natAbs) + 1

theorem small (cmd : Simple A) {U H : ℕ} (h : cmd.bound ≤ H)
    {x : Phase d C} (hx : ∀ i c, (x i c).natAbs ≤ U) :
    (cmd.step x).Small (tier A.grade) U H := by
  cases cmd with
  | col z =>
    rw [bound] at h
    exact small_column (by omega) (by omega)
  | row a _ i k =>
    rw [bound] at h
    refine small_yShift (by omega) fun j c => ?_
    rw [vecMulVec_apply, Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (hx _ _) ((Finset.le_sup (Finset.mem_univ j)).trans (Nat.le_of_lt h))

/-- Simple commands are invariant under relevant changes of frame. -/
theorem stable (cmd : Simple A) {R : Type*} [CommRing R]
    (g : GL d R)
    (hg : ∀ a ∈ A.units, g.val *ᵥ (fun j => (a j : R)) = fun j => (a j : R))
    (x : Phase d C) :
    transport g (Position.map (Int.castRingHom _) (cmd.step x)) =
      Position.map (Int.castRingHom _) (cmd.step x) := by
  cases cmd with
  | col z => simp [step]
  | row a ha i k =>
    have e : (vecMulVec (k • a) (x i)).map (Int.castRingHom R) =
        vecMulVec ((k : R) • fun j => (a j : R)) (fun c => (x i c : R)) := by
      ext; rw [map_apply, vecMulVec_apply, vecMulVec_apply, Pi.smul_apply]; simp
    rw [step, map_yShift, transport_yShift, e, mul_vecMulVec, mulVec_smul, hg _ ha]

end Simple

namespace Cmd

def run (l : List (Cmd A v)) (x : Phase d C) : Panel d C ℤ :=
  (l.map fun cmd => cmd.step x).prod

@[simp] theorem run_nil (x : Phase d C) : run (A := A) (v := v) [] x = 1 := rfl

theorem run_cons (cmd : Cmd A v) (l) (x : Phase d C) :
    run (cmd :: l) x = cmd.step x * run l x := rfl

theorem run_append (l r : List (Cmd A v)) (x : Phase d C) :
    run (l ++ r) x = run l x * run r x := by simp [run]

/-! ## Reachability -/

variable (A v)

/-- A target reachable uniformly by a word. -/
def Reach (f : ∀ C, Phase d C → Panel d C ℤ) : Prop :=
  ∃ l : List (Cmd A v), ∀ C x, run l x = f C x

variable {A v}

namespace Reach

variable {f f' : ∀ C, Phase d C → Panel d C ℤ}

theorem congr (h : Reach A v f) (e : ∀ C x, f C x = f' C x) : Reach A v f' :=
  (funext fun C => funext (e C)) ▸ h

theorem step (cmd : Cmd A v) : Reach A v (fun _ => cmd.step) :=
  ⟨[cmd], by simp [run_cons]⟩

theorem one : Reach A v (fun _ _ => 1) := ⟨[], by simp⟩

theorem mul (h : Reach A v f) (h' : Reach A v f') :
    Reach A v (fun C x => f C x * f' C x) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨r, hr⟩ := h'
  exact ⟨l ++ r, fun C x => by rw [run_append, hl, hr]⟩

theorem col (z : ℤ) : Reach A v (fun C _ => column d C z) :=
  step (.plain (.col z))

theorem loop (g : GL d ℤ) (hg : g.val ∈ A.loop v) :
    Reach A v (fun C _ => yStep C g) :=
  step (.loop g hg)

theorem loop_conj {y : ∀ C, Phase d C → Matrix d C ℤ}
    (h : Reach A v (fun C x => yShift (y C x)))
    {g : Matrix d d ℤ} (hg : g ∈ A.loop v) :
    Reach A v (fun C x => yShift (g * y C x)) := by
  let u := (A.loop_tri hg).isUnit.unit
  have hi : u⁻¹.val ∈ A.loop v := by simpa [u] using A.loop_inv hg
  refine (((loop u hg).mul h).mul (loop u⁻¹ hi)).congr fun C x => ?_
  rw [map_inv, yStep_yShift]
  rfl

theorem loops {y : ∀ C, Phase d C → Matrix d C ℤ}
    (h : Reach A v (fun C x => yShift (y C x)))
    {l : List (Matrix d d ℤ)} (hl : ∀ g ∈ l, g ∈ A.loop v) :
    Reach A v (fun C x => yShift (l.prod * y C x)) := by
  induction l with
  | nil => simpa
  | cons g l ih =>
    simp only [List.prod_cons, Matrix.mul_assoc]
    exact (ih (fun _ hj => hl _ (List.mem_cons_of_mem _ hj))).loop_conj
      (hl g List.mem_cons_self)

variable (A v)

theorem row (i : d ⊕ d) (a : d → ℤ) :
    Reach A v (fun _ x => yShift (vecMulVec a (x i))) := by
  suffices ∀ k : ℤ, Reach A v (fun _ x => yShift (vecMulVec (k • a) (x i))) from
    by simpa only [one_smul] using this 1
  have h : a ∈ (⊤ : Submodule ℤ (d → ℤ)) := trivial
  rw [← A.span v] at h
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, b, hb, rfl⟩ := ha
    intro k
    have : Reach A v (fun _ x => yShift (vecMulVec (k • b) (x i))) :=
      step (.plain (.row b hb i k))
    exact (this.loops hl).congr fun C x => by rw [mul_vecMulVec, mulVec_smul]
  | zero => intro k; exact one.congr fun _ _ => by simp
  | add _ _ _ _ ha hb =>
    intro k
    exact ((ha k).mul (hb k)).congr fun _ _ => by rw [smul_add, add_vecMulVec, yShift_add]
  | smul z _ _ ha =>
    intro k
    exact (ha (k * z)).congr fun _ _ => by rw [mul_smul]

theorem rows (z : Matrix d (d ⊕ d) ℤ) :
    Reach A v (fun _ x => yShift (z * x)) := by
  have h (s : Finset (d ⊕ d)) :
      Reach A v (fun _ x => yShift (∑ i ∈ s, vecMulVec (z.col i) (x i))) := by
    induction s using Finset.induction_on with
    | empty => simpa using (one (A := A) (v := v))
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, yShift_add]
      exact (row A v _ _).mul ih
  refine (h Finset.univ).congr fun C x => congrArg yShift ?_
  exact Matrix.ext fun _ _ => Matrix.sum_apply ..

theorem phase :
    Reach A v (fun _ x => shift x) := by
  refine ((((col 1).mul (rows A v (fromCols 1 0))).mul (col (-1))).mul
    (rows A v (fromCols (-1) 1))).congr fun C x => ?_
  rw [← fromRows_toRows x]
  simp only [fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul,
    add_zero, shift_fromRows_eq, neg_add_eq_sub]

end Reach

/-- A phase program uniform in the number of cells and the displacement. -/
def program (A : Arm K d) (v : InfinitePlace K) : List (Cmd A v) :=
  Classical.choose (Reach.phase A v)

theorem run_program (A : Arm K d) (v : InfinitePlace K) (x : Phase d C) :
    run (program A v) x = shift x :=
  Classical.choose_spec (Reach.phase A v) C x

end Cmd

/-! ## Slots and the exchange permutation

We reassociate products compared with `Atlas.exchange`, so an outer
buffer factor sits next to a "sheet" factor with free modular loop
action. This will feed directly to the loop gate.
-/

abbrev Label (d C : Type) [Fintype d] [DecidableEq d] (V : ℕ) := Panel d C (ZMod V)
abbrev Carrier (d C : Type) (U : ℕ) := Payload (d ⊕ d) C U
abbrev Sheet (d C : Type) [Fintype d] [DecidableEq d] (U V : ℕ) :=
  Label d C V × Carrier d C U

open Equiv

variable {U V H : ℕ} {B : Type}

/-- Action for calling the loop gate. -/
def sheetAction : GL d (ZMod V) →* Perm (Sheet d C U V) where
  toFun g := prodCongr (Equiv.mulLeft (yStep C g)) (.refl _)
  map_one' := Perm.ext fun s => by simp
  map_mul' g h := Perm.ext fun s => by simp [Prod.map]

@[simp] theorem sheetAction_apply (g : GL d (ZMod V)) (s : Sheet d C U V) :
    sheetAction g s = (yStep C g * s.1, s.2) := rfl

theorem sheetAction_free (s : Sheet d C U V) :
    Function.Injective (fun g => sheetAction g s) :=
  fun _ _ e => yStep_injective (mul_right_cancel (congrArg Prod.fst e))

def controlled :
    (Carrier d C U → Panel d C ℤ) →* Perm (Sheet d C U V × B) :=
  (prodAssoc ..).symm.permCongrHom.toMonoidHom.comp Atlas.control

@[simp] theorem controlled_apply (f : Carrier d C U → Panel d C ℤ) (s : Sheet d C U V × B) :
    controlled f s = ((reduce V (f s.1.2) * s.1.1, s.1.2), s.2) := rfl

theorem controlled_loop (g : GL d ℤ) :
    controlled (fun _ => yStep C g) =
      (sheetAction (GeneralLinearGroup.map (Int.castRingHom (ZMod V)) g)).prodCongr
        (.refl B) (α₁ := Sheet d C U V) := by
  exact Perm.ext fun s => by simp [reduce, Prod.map]

variable [Fintype C] [NeZero V] {b : d → ℕ} (T : Atlas (tier b) C U V H)

def update : Perm (Sheet d C U V × B) :=
  (prodAssoc ..).symm.permCongrHom T.update

@[simp] theorem update_apply (s : Sheet d C U V × B) :
    update T s = ((s.1.1, T.read s.1.1 - s.1.2), s.2) := rfl

def swap : Perm (Sheet d C U V × B) :=
  (prodAssoc ..).symm.permCongrHom T.exchange

theorem swap_pack [NeZero U] (c : T.Coarse) (i j : Carrier d C U) (x : B) :
    swap T ((T.pack c i, j), x) = ((T.pack c j, i), x) :=
  congrArg ((prodAssoc ..).symm) (T.exchange_pack c i j x)

theorem swap_eq :
    swap T (B := B) = controlled (fun i => shift (-payloadVal i)) *
      update T * controlled (fun i => shift (payloadVal i)) := by
  rw [swap, Atlas.exchange, map_mul, map_mul]
  rfl

variable (A v) [NeZero U]

def length : ℕ :=
  (Cmd.program A v).length + 1 + (Cmd.program A v).length

/-- To implement an exchange (with additive cost), suffice a carrier update
and each command from a fixed word. -/
theorem induction_swap
    (works : ℕ → Perm (Sheet d C U V × B) → Prop)
    (one : works 0 1)
    (mul : ∀ {m n f g}, works m f → works n g → works (m + n) (f * g))
    (upd : works 1 (update T))
    (step : ∀ cmd ∈ Cmd.program A v, ∀ x : Carrier d C U → Phase d C,
      (∀ j i c, (x j i c).natAbs ≤ U) →
      works 1 (controlled (fun j => cmd.step (x j)))) :
    works (length A v) (swap T) := by
  have move (x : Carrier d C U → Phase d C) (hx : ∀ j i c, (x j i c).natAbs ≤ U) :
      works (Cmd.program A v).length (controlled (fun j => shift (x j))) := by
    simp_rw [← Cmd.run_program A v]
    generalize Cmd.program A v = l at step ⊢
    induction l with
    | nil =>
      change works _ (controlled 1)
      simpa
    | cons cmd l ih =>
      simp only [List.length_cons, Cmd.run_cons]
      rw [Nat.add_comm]
      change works _ (controlled ((fun j => cmd.step (x j)) * (fun j => Cmd.run l (x j))))
      rw [map_mul]
      exact mul (step cmd List.mem_cons_self x hx)
        (ih fun cmd' hc => step cmd' (List.mem_cons_of_mem _ hc))
  have h (j : Carrier d C U) (i : d ⊕ d) (c : C) :
      (payloadVal j i c).natAbs ≤ U := by
    have := payloadVal_mem j i c
    omega
  rw [swap_eq]
  exact mul (mul (move _ fun j i c => by simpa using h j i c) upd) (move _ h)

end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
