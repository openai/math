module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.DeterminantCost
public import OAI.NumberTheory.Transcendence.VolumeComparison.Port

/-!
# Running arithmetic gates

Used for operand comparisons (*p-adic Schanuel* §8 and *Arithmetic estimates* §§H9, 13).
One stage: convergence/field of evaluation, arithmetic, costs.
Through-index: `pilot`, giving bounded changes of basis in the kiln.
Bridges script evaluation (composing such changes) and evaluation
of the denoted arithmetic gates themselves.

Credits as for `CompatibleLocalPrices.Air` and the imported files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation PeriodBounds Matrix Filter
open scoped Kronecker

variable {J K : Type} [Field K] [Fintype J]

namespace Port

variable {X Y Z W : Type} {f : ValuationType} (p : Port J K f)

abbrev Absolute (M : Matrix X Y (Puiseux J K)) := Puiseux.AbsoluteM p.σ p.z M

abbrev coeffHom : K →+* ℂ := f.down.toRingHom.comp p.σ

@[simp] lemma evalM_C (M : Matrix X Y K) :
    p.evalM (M.map HahnSeries.C) = M.map p.coeffHom := by
  unfold evalM
  rw [Puiseux.evalM_C]
  rfl

@[simp] lemma evalM_zero :
    p.evalM 0 = (0 : Matrix X Y ℂ) := by
  ext; simp [evalM_apply]

@[simp] lemma evalM_neg (M : Matrix X Y (Puiseux J K)) :
    p.evalM (-M) = -p.evalM M := by
  ext; simp [evalM_apply]

@[simp] lemma evalM_one [DecidableEq X] :
    p.evalM 1 = (1 : Matrix X X ℂ) := by
  unfold evalM
  rw [Puiseux.evalM_one]
  exact Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

@[simp] lemma evalM_pmat [DecidableEq X] (e : X ≃ Y) :
    p.evalM (e.pmat _) = e.pmat ℂ := by
  rw [← e.pmat_map (HahnSeries.C : K →+* Puiseux J K), evalM_C, Equiv.pmat_map]

lemma evalM_reindex (e : X ≃ Z) (d : Y ≃ W) (M : Matrix X Y (Puiseux J K)) :
    p.evalM (reindex e d M) = reindex e d (p.evalM M) := rfl

section
variable [CompleteSpace f.Top] {p} {M : Matrix X Y (Puiseux J K)}

lemma evalM_add {N : Matrix X Y (Puiseux J K)}
    (h : p.Absolute M) (k : p.Absolute N) :
    p.evalM (M + N) = p.evalM M + p.evalM N := by
  unfold evalM
  rw [Puiseux.evalM_add h k, Matrix.map_add _ (_root_.map_add _)]

lemma evalM_mul [Fintype Y] {N : Matrix Y Z (Puiseux J K)}
    (h : p.Absolute M) (k : p.Absolute N) :
    p.evalM (M * N) = p.evalM M * p.evalM N := by
  unfold evalM
  rw [Puiseux.evalM_mul h k, Matrix.map_mul]

lemma evalM_kron {N : Matrix Z W (Puiseux J K)}
    (h : p.Absolute M) (k : p.Absolute N) :
    p.evalM (M ⊗ₖ N) = p.evalM M ⊗ₖ p.evalM N := by
  unfold evalM
  rw [Puiseux.evalM_kron h k]
  ext; exact _root_.map_mul f.down _ _

end

/-- Absolute convergence and values in the field in use. -/
structure Clear (M : Matrix X Y (Puiseux J K)) : Prop where
  abs : p.Absolute M
  field : InMat f.K (p.evalM M)

/-- Also a bound on the log of the operator norm (in raw units, i.e.
after multiplication by charge t > 0). -/
structure Metered [Fintype X] [Fintype Y] (t c : ℝ) (M : Matrix X Y (Puiseux J K)) : Prop
    extends Clear p M where
  cost : f.On (p.evalM M) (Real.exp (c/t))

variable {p} {M : Matrix X Y (Puiseux J K)} {t c d : ℝ}

namespace Clear

lemma zero : p.Clear (0 : Matrix X Y (Puiseux J K)) :=
  ⟨fun _ _ => Puiseux.absolute_zero, by rw [evalM_zero]; exact .zero⟩

lemma neg (h : p.Clear M) : p.Clear (-M) :=
  ⟨fun x y => (h.abs x y).neg, by rw [evalM_neg]; exact h.field.neg⟩

lemma one [DecidableEq X] : p.Clear (1 : Matrix X X (Puiseux J K)) :=
  ⟨Puiseux.absoluteM_one, by rw [evalM_one]; exact .one⟩

lemma pmat [DecidableEq X] (e : X ≃ Y) : p.Clear (e.pmat _) := by
  constructor
  · rw [← e.pmat_map (HahnSeries.C : K →+* Puiseux J K)]
    exact Puiseux.absoluteM_C _
  · rw [evalM_pmat]; exact .pmat _

lemma reindex (h : p.Clear M) (e : X ≃ Z) (d : Y ≃ W) :
    p.Clear (reindex e d M) :=
  ⟨fun _ _ => h.abs _ _, fun _ _ => h.field _ _⟩

variable [CompleteSpace f.Top]

lemma add {N : Matrix X Y (Puiseux J K)}
    (h : p.Clear M) (k : p.Clear N) : p.Clear (M + N) :=
  ⟨h.abs.add k.abs, by rw [evalM_add h.abs k.abs]; exact h.field.add k.field⟩

lemma mul [Fintype Y] {N : Matrix Y Z (Puiseux J K)}
    (h : p.Clear M) (k : p.Clear N) : p.Clear (M * N) :=
  ⟨h.abs.mul k.abs, by rw [evalM_mul h.abs k.abs]; exact h.field.mul k.field⟩

lemma kron {N : Matrix Z W (Puiseux J K)}
    (h : p.Clear M) (k : p.Clear N) : p.Clear (M ⊗ₖ N) :=
  ⟨h.abs.kron k.abs, by rw [evalM_kron h.abs k.abs]; exact h.field.kron k.field⟩

end Clear

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

namespace Metered

lemma mono (h : p.Metered t c M) (ht : 0 < t) (e : c ≤ d) : p.Metered t d M :=
  ⟨h.toClear, h.cost.mono (Real.exp_le_exp.mpr (by gcongr))⟩

lemma one [DecidableEq X] : p.Metered t 0 (1 : Matrix X X (Puiseux J K)) :=
  ⟨.one, by rw [evalM_one, zero_div, Real.exp_zero]; exact .one⟩

lemma pmat [DecidableEq X] (e : X ≃ Y) : p.Metered t 0 (e.pmat _) :=
  ⟨.pmat _, by rw [evalM_pmat, zero_div, Real.exp_zero]; exact .perm _⟩

lemma reindex (h : p.Metered t c M) (e : X ≃ Z) (g : Y ≃ W) :
    p.Metered t c (reindex e g M) := by
  refine ⟨h.toClear.reindex e g, ?_⟩
  classical
  rw [evalM_reindex, Equiv.reindex_pmat]
  simpa only [one_mul, mul_one] using
    ((ValuationType.On.perm e).mul h.cost).mul (ValuationType.On.perm g.symm)

variable [CompleteSpace f.Top]

lemma mul {N : Matrix Y Z (Puiseux J K)}
    (h : p.Metered t c M) (k : p.Metered t d N) :
    p.Metered t (c + d) (M * N) := by
  refine ⟨h.toClear.mul k.toClear, ?_⟩
  rw [evalM_mul h.abs k.abs, add_div, Real.exp_add]
  exact h.cost.mul k.cost

lemma kron {N : Matrix Z W (Puiseux J K)}
    (h : p.Metered t c M) (k : p.Metered t d N) :
    p.Metered t (c + d) (M ⊗ₖ N) := by
  refine ⟨h.toClear.kron k.toClear, ?_⟩
  rw [evalM_kron h.abs k.abs, add_div, Real.exp_add]
  exact h.cost.kronecker k.cost

end Metered

variable [DecidableEq X] [DecidableEq Y] {A : Air J K X}

/-- Clear in both directions. -/
def Qualified (p : Port J K f) (A : Air J K X) :=
  p.Clear A.val ∧ p.Clear (A⁻¹).val

/-- Metered in both directions. -/
def Rated (p : Port J K f) (t c : ℝ) (A : Air J K X) :=
  p.Metered t c A.val ∧ p.Metered t c (A⁻¹).val

lemma Rated.qualified (h : p.Rated t c A) : p.Qualified A := ⟨h.1.toClear, h.2.toClear⟩

lemma Rated.mono (h : p.Rated t c A) (ht : 0 < t) (e : c ≤ d) : p.Rated t d A :=
  ⟨h.1.mono ht e, h.2.mono ht e⟩

namespace Qualified

lemma inv (h : p.Qualified A) : p.Qualified A⁻¹ := ⟨h.2, h.1⟩

lemma one : p.Qualified (1 : Air J K X) := ⟨.one, .one⟩
lemma perm (e : X ≃ X) : p.Qualified (glPerm _ e) := ⟨.pmat _, .pmat _⟩
lemma reindex (h : p.Qualified A) (e : X ≃ Y) :
    p.Qualified (Groups.glReindex e A) := ⟨h.1.reindex _ _, h.2.reindex _ _⟩

variable [CompleteSpace f.Top]

lemma mul {B : Air J K X} (h : p.Qualified A) (k : p.Qualified B) :
    p.Qualified (A * B) :=
  ⟨h.1.mul k.1, k.2.mul h.2⟩

lemma kron {B : Air J K Y} (h : p.Qualified A) (k : p.Qualified B) :
    p.Qualified (Groups.glTens (A, B)) := ⟨h.1.kron k.1, h.2.kron k.2⟩

end Qualified

namespace Rated

lemma inv (h : p.Rated t c A) : p.Rated t c A⁻¹ := ⟨h.2, h.1⟩

lemma one : p.Rated t 0 (1 : Air J K X) := ⟨.one, .one⟩
lemma perm (e : X ≃ X) : p.Rated t 0 (glPerm _ e) := ⟨.pmat _, .pmat _⟩
lemma reindex (h : p.Rated t c A) (e : X ≃ Y) :
    p.Rated t c (Groups.glReindex e A) := ⟨h.1.reindex _ _, h.2.reindex _ _⟩

variable [CompleteSpace f.Top]

lemma mul {B : Air J K X} (h : p.Rated t c A) (k : p.Rated t d B) :
    p.Rated t (c + d) (A * B) :=
  ⟨h.1.mul k.1, by rw [add_comm]; exact k.2.mul h.2⟩

lemma kron {B : Air J K Y} (h : p.Rated t c A) (k : p.Rated t d B) :
    p.Rated t (c + d) (Groups.glTens (A, B)) := ⟨h.1.kron k.1, h.2.kron k.2⟩

end Rated

lemma Qualified.forward [CompleteSpace f.Top] (h : p.Qualified A) :
    p.evalM A.val * p.evalM (A⁻¹).val = 1 := by
  rw [← evalM_mul h.1.abs h.2.abs, Units.mul_inv, evalM_one]

lemma Qualified.backward [CompleteSpace f.Top] (h : p.Qualified A) :
    p.evalM (A⁻¹).val * p.evalM A.val = 1 :=
  h.inv.forward

lemma Rated.tide_le [CompleteSpace f.Top] [Nonempty X]
    (h : p.Rated t c A) (ht : 0 < t) : |tide f t (p.evalM A.val)| ≤ c :=
  abs_tide_le _ ht h.1.cost h.qualified.forward h.2.cost

end Port

variable {ι : Type}

namespace Ferry

/-! Making sequences of proposed matrices into `Mov`. -/

def sound {Y : Type} [Fintype Y] [DecidableEq Y] (f : ValuationType) (A B : Matrix Y Y ℂ) : Prop :=
  InMat f.K A ∧ InMat f.K B ∧ A * B = 1 ∧ B * A = 1

variable {m : ValuedScale ι} (X : Safe m) (A B : Mats X.toFrame X)

def matchesAtSound (d : Mov X X) : Prop :=
  ∀ i, sound m.fire (A i) (B i) → d.mat i = A i ∧ d.back i = B i

open Classical in
/-- A totalized constructor from square arrays. -/
def make : Mov X X :=
  if h : ∃ d, matchesAtSound X A B d then h.choose else .ident _

lemma make_spec (h : ∀ᶠ i in m.U, sound m.fire (A i) (B i))
    (ha : AdmissibleGate.Limited m A) (hb : AdmissibleGate.Limited m B) :
    matchesAtSound X A B (make X A B) := by
  classical
  let P i := sound m.fire (A i) (B i)
  let clamp (D : Mats X.toFrame X) (i : ι) := if P i then D i else 1
  have lim {D} (hD : AdmissibleGate.Limited (X := X.toFrame) (Y := X.toFrame) m D) :
      AdmissibleGate.Limited (X := X.toFrame) (Y := X.toFrame) m (clamp D) := by
    obtain ⟨c, hc⟩ := hD
    exact ⟨c, (h.and hc).mono fun i hi => by
      simp only [clamp, ite_eq_left (show P _ from hi.1)]
      exact hi.2⟩
  have k (i) : sound m.fire (clamp A i) (clamp B i) := by
    simp only [clamp]
    split
    · assumption
    · exact ⟨.one, .one, one_mul _, one_mul _⟩
  have ex : ∃ d, matchesAtSound X A B d :=
    ⟨⟨⟨_, _, fun i => (k i).2.2.1, fun i => (k i).2.2.2, fun i => (k i).1, fun i => (k i).2.1⟩,
      lim ha, lim hb⟩,
      fun i hi => ⟨ite_eq_left hi, ite_eq_left hi⟩⟩
  rw [make, dite_eq_left ex]
  exact ex.choose_spec

end Ferry

/-- Totalized realization as bounded moves. Assuming completeness
and eventual bounded rating (as in `pilot_spec`), it agrees with
series evaluation at every qualified stage. Otherwise do not rely
on its value (in particular, no inference about convergence or
bounds on evaluations from bounds on this `Mov` alone). -/
def pilot (m : ValuedScale ι) (p : ι → Port J K m.fire) : Program m (Fleet J K) :=
  fun X A => Ferry.make (X.safe m) (fun i => (p i).evalM (A i).val)
    (fun i => (p i).evalM ((A i)⁻¹).val)

def Port.Traces {f : ValuationType} (p : Port J K f)
    {X : Type} [DecidableEq X] [Fintype X] (A : Air J K X) (B : GL X ℂ) : Prop :=
  p.Qualified A ∧ B.val = p.evalM A.val ∧ (B⁻¹).val = p.evalM (A⁻¹).val

lemma pilot_spec {m : ValuedScale ι} [CompleteSpace m.fire.Top]
    {p : ι → Port J K m.fire} {X : Reg ι} {A : Fleet J K X} {c : ℝ}
    (h : ∀ᶠ i in m.U, (p i).Rated (m.t i) c (A i))
    {i} (hi : (p i).Qualified (A i)) :
    (p i).Traces (A i) (hereGL (pilot m p X A) i) := by
  have good (b) (hb : (p b).Qualified (A b)) :
      Ferry.sound m.fire ((p b).evalM (A b).val) ((p b).evalM ((A b)⁻¹).val) :=
    ⟨hb.1.field, hb.2.field, hb.forward, hb.backward⟩

  exact ⟨hi, Ferry.make_spec (X.safe m) (fun i => (p i).evalM (A i).val)
    (fun i => (p i).evalM ((A i)⁻¹).val) (h.mono fun i h => good i h.qualified)
    ⟨c, h.mono fun _ h => h.1.cost⟩ ⟨c, h.mono fun _ h => h.2.cost⟩ i (good i hi)⟩

lemma pilot_congr {m : ValuedScale ι} {I L : Type} [Field L] [Fintype I]
    {p : ι → Port J K m.fire} {q : ι → Port I L m.fire} {X : Reg ι}
    {A : Fleet J K X} {B : Fleet I L X}
    (h : ∀ i, (p i).evalM (A i).val = (q i).evalM (B i).val)
    (k : ∀ i, (p i).evalM ((A i)⁻¹).val = (q i).evalM ((B i)⁻¹).val) :
    pilot m p X A = pilot m q X B :=
  congrArg₂ (Ferry.make _) (funext h) (funext k)

namespace Port.Traces

variable {f : ValuationType} {p : Port J K f} {X Y : Type} [DecidableEq X] [Fintype X]
  [DecidableEq Y] [Fintype Y] {A : Air J K X} {A' : GL X ℂ}

lemma inv (h : p.Traces A A') : p.Traces A⁻¹ A'⁻¹ := ⟨h.1.inv, h.2.2, h.2.1⟩

lemma one : p.Traces (1 : Air J K X) 1 := ⟨.one, (evalM_one _).symm, (evalM_one _).symm⟩

lemma perm (e : X ≃ X) : p.Traces (glPerm _ e) (glPerm _ e) :=
  ⟨.perm _, (evalM_pmat _ _).symm, (evalM_pmat _ _).symm⟩

lemma reindex (h : p.Traces A A') (e : X ≃ Y) :
    p.Traces (Groups.glReindex e A) (Groups.glReindex e A') :=
  ⟨h.1.reindex _, congrArg (Matrix.reindex e e) h.2.1,
    congrArg (Matrix.reindex e e) h.2.2⟩

variable [CompleteSpace f.Top]

lemma of_val (h : p.Qualified A) (k : A'.val = p.evalM A.val) : p.Traces A A' :=
  ⟨h, k, left_inv_eq_right_inv (Units.inv_mul A') (k.symm ▸ h.forward)⟩

lemma mul {B : Air J K X} {B' : GL X ℂ} (h : p.Traces A A') (k : p.Traces B B') :
    p.Traces (A * B) (A' * B') := by
  refine of_val (h.1.mul k.1) ?_
  change A'.val * B'.val = p.evalM (A.val * B.val)
  rw [evalM_mul h.1.1.abs k.1.1.abs, h.2.1, k.2.1]

lemma kron {B : Air J K Y} {B' : GL Y ℂ} (h : p.Traces A A') (k : p.Traces B B') :
    p.Traces (Groups.glTens (A, B)) (Groups.glTens (A', B')) := by
  refine of_val (h.1.kron k.1) ?_
  change A'.val ⊗ₖ B'.val = p.evalM (A.val ⊗ₖ B.val)
  rw [evalM_kron h.1.1.abs k.1.1.abs, h.2.1, k.2.1]

end Port.Traces

namespace Script

variable {G : Reg ι → Type*} {X : Reg ι}

section
variable {f : ValuationType} [CompleteSpace f.Top] {p : Port J K f} {i : ι}
  {a : ∀ Y, G Y → Air J K (Y i)} {s : Script G X}

lemma qualified_denote (h : s.All fun _ g => p.Qualified (a _ g)) :
    p.Qualified (s.denote i a) := by
  induction s with
  | leaf => exact h
  | perm => exact .perm _
  | seq _ _ u v => exact (v h.2).mul (u h.1)
  | tensor _ _ u v => exact (u h.1).kron (v h.2)
  | reindex _ _ u => exact (u h).reindex _

lemma traces_denote {b : ∀ Y, G Y → GL (Y i) ℂ}
    (h : s.All fun _ g => p.Traces (a _ g) (b _ g)) :
    p.Traces (s.denote i a) (s.denote i b) := by
  induction s with
  | leaf => exact h
  | perm => exact .perm _
  | seq _ _ u v => exact (v h.2).mul (u h.1)
  | tensor _ _ u v => exact (u h.1).kron (v h.2)
  | reindex _ _ u => exact (u h).reindex _

lemma rated_denote {t c : ℝ} (h : s.All fun _ g => p.Rated t c (a _ g)) :
    p.Rated t (s.gates.length * c) (s.denote i a) := by
  induction s with
  | leaf =>
    simp only [denote, gates, List.length_singleton, Nat.cast_one, one_mul]; exact h
  | perm => rw [gates, List.length_nil, Nat.cast_zero, zero_mul]; exact .perm _
  | seq _ _ u v =>
    rw [gates, List.length_append, Nat.cast_add, add_mul, add_comm]
    exact (v h.2).mul (u h.1)
  | tensor _ _ u v =>
    rw [gates, List.length_append, Nat.cast_add, add_mul]
    exact (u h.1).kron (v h.2)
  | reindex _ _ u => exact (u h).reindex _

variable {s : Script (Fleet J K) X}

lemma qualified_fleet (h : s.All fun _ g => p.Qualified (g i)) :
    p.Qualified (s.fleet i) :=
  s.qualified_denote h

lemma rated_fleet {t c : ℝ} (h : s.All fun _ g => p.Rated t c (g i)) :
    p.Rated t (s.gates.length * c) (s.fleet i) :=
  s.rated_denote h

end

variable {m : ValuedScale ι} [CompleteSpace m.fire.Top]
  {p : ι → Port J K m.fire} {s : Script (Fleet J K) X} {c : ℝ}

lemma traces_pilot (h : s.All fun _ g => ∀ᶠ i in m.U, (p i).Rated (m.t i) c (g i))
    {i} (hi : s.All fun _ g => (p i).Qualified (g i)) :
    (p i).Traces (s.fleet i) (hereGL (s.eval (pilot m p)) i) := by
  rw [hereGL_eval]
  exact traces_denote ((all_and.mpr ⟨h, hi⟩).imp fun _ _ k => pilot_spec k.1 k.2)

lemma eventually_traces_pilot
    (h : s.All fun _ g => ∀ᶠ i in m.U, (p i).Rated (m.t i) c (g i)) :
    ∀ᶠ i in m.U, (p i).Traces (s.fleet i) (hereGL (s.eval (pilot m p)) i) := by
  have : ∀ᶠ i in m.U, s.All fun _ g => (p i).Qualified (g i) :=
    eventually_all.mpr (h.imp fun _ _ k => k.mono fun _ u => u.qualified)
  exact this.mono fun _ => traces_pilot h

end Script

end OAI.NumberTheory.Transcendence.VolumeComparison
