module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ArithmeticGates
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.LatticeExpression
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Base

/-!
# Gate costs for scored expressions

Packet arithmetic in *Arithmetic estimates* §§H9,13 uses rated gates with
determinant absolute value one. `Free` is the qualitative condition
(absolute convergence respecting the coefficient field both ways,
and the determinant condition at this evaluation); `Spot` includes
the norm estimates.

Also two general specialization lemmas, and the semantics of a
scored expression in terms of specialization (even without
assuming costs).

References and credits as in `Pilot`, `Air`, `LatticeExpression`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds

variable {J K : Type} [Fintype J] [Field K]

namespace Port
variable {f : ValuationType} (p : Port J K f)
  {X : Type} [Fintype X] [DecidableEq X]

structure Free (A : Air J K X) : Prop where
  qualified : p.Qualified A
  det : f.v (p.evalM A.val).det = 1

structure Spot (t c : ℝ) (A : Air J K X) : Prop where
  rated : p.Rated t c A
  det : f.v (p.evalM A.val).det = 1

variable {p} {t c d : ℝ} {A : Air J K X}

lemma Spot.qualified (h : p.Spot t c A) : p.Qualified A := h.rated.qualified

lemma Spot.free (h : p.Spot t c A) : p.Free A := ⟨h.qualified, h.det⟩

lemma Spot.mono (h : p.Spot t c A) (ht : 0 < t) (k : c ≤ d) :
    p.Spot t d A := ⟨h.rated.mono ht k, h.det⟩

variable {Y : Type} [Fintype Y] [DecidableEq Y]

open Matrix
open scoped Kronecker

namespace Free

lemma one : p.Free (1 : Air J K X) := by
  refine ⟨.one, ?_⟩
  simp

lemma perm (e : X ≃ X) : p.Free (glPerm _ e) := by
  refine ⟨.perm _, ?_⟩
  rw [glPerm_val, evalM_pmat, Equiv.det_pmat]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> simp [h]

lemma reindex (h : p.Free A) (e : X ≃ Y) : p.Free (Groups.glReindex e A) := by
  refine ⟨h.qualified.reindex _, ?_⟩
  change f.v (Matrix.reindex e e (p.evalM A.val)).det = 1
  rw [det_reindex_self, h.det]

variable [CompleteSpace f.Top]

lemma mul {B : Air J K X} (h : p.Free A) (k : p.Free B) : p.Free (A * B) := by
  refine ⟨h.qualified.mul k.qualified, ?_⟩
  change f.v (p.evalM (A.val * B.val)).det = 1
  rw [evalM_mul h.qualified.1.abs k.qualified.1.abs,
    det_mul, map_mul, h.det, k.det, one_mul]

lemma kron {B : Air J K Y} (h : p.Free A) (k : p.Free B) :
    p.Free (Groups.glTens (A, B)) := by
  refine ⟨h.qualified.kron k.qualified, ?_⟩
  change f.v (p.evalM (A.val ⊗ₖ B.val)).det = 1
  rw [evalM_kron h.qualified.1.abs k.qualified.1.abs,
    det_kronecker, map_mul, map_pow, map_pow, h.det, k.det, one_pow, one_pow, one_mul]

lemma inv (h : p.Free A) : p.Free A⁻¹ := by
  refine ⟨h.qualified.inv, ?_⟩
  simpa only [det_mul, map_mul, h.det, one_mul, det_one, map_one] using
    congrArg (fun M => f.v M.det) h.qualified.forward

end Free

namespace Spot

lemma one : p.Spot t 0 (1 : Air J K X) :=
  ⟨.one, Free.one.det⟩

lemma perm (e : X ≃ X) : p.Spot t 0 (glPerm _ e) :=
  ⟨.perm _, (Free.perm e).det⟩

lemma reindex (h : p.Spot t c A) (e : X ≃ Y) : p.Spot t c (Groups.glReindex e A) :=
  ⟨h.rated.reindex _, (h.free.reindex _).det⟩

variable [CompleteSpace f.Top]

lemma mul {B : Air J K X} (h : p.Spot t c A) (k : p.Spot t d B) :
    p.Spot t (c + d) (A * B) :=
  ⟨h.rated.mul k.rated, (h.free.mul k.free).det⟩

lemma kron {B : Air J K Y} (h : p.Spot t c A) (k : p.Spot t d B) :
    p.Spot t (c + d) (Groups.glTens (A, B)) :=
  ⟨h.rated.kron k.rated, (h.free.kron k.free).det⟩

lemma inv (h : p.Spot t c A) : p.Spot t c A⁻¹ :=
  ⟨h.rated.inv, h.free.inv.det⟩

end Spot

end Port

namespace Script

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {G : Reg ι → Type*} {X : Reg ι}
  {f : ValuationType} [CompleteSpace f.Top] {p : Port J K f} {i : ι}
  {a : ∀ Y, G Y → Air J K (Y i)} {s : Script G X}
  {t c : ℝ}

lemma free_denote (h : s.All fun _ g => p.Free (a _ g)) :
    p.Free (s.denote i a) := by
  induction s with
  | leaf => exact h
  | perm => exact .perm _
  | seq _ _ u v => exact (v h.2).mul (u h.1)
  | tensor _ _ u v => exact (u h.1).kron (v h.2)
  | reindex _ _ u => exact (u h).reindex _

lemma spot_denote (h : s.All fun _ g => p.Spot t c (a _ g)) :
    p.Spot t (s.gates.length * c) (s.denote i a) :=
  ⟨s.rated_denote (h.imp fun _ _ h => h.rated),
    (s.free_denote (h.imp fun _ _ h => h.free)).det⟩

variable {s : Script (Fleet J K) X}

lemma free_fleet (h : s.All fun _ g => p.Free (g i)) :
    p.Free (s.fleet i) :=
  s.free_denote h

lemma spot_fleet (h : s.All fun _ g => p.Spot t c (g i)) :
    p.Spot t (s.gates.length * c) (s.fleet i) :=
  s.spot_denote h

section
open Filter

variable {m : ValuedScale ι} [CompleteSpace m.fire.Top] {p : ι → Port J K m.fire}

/-- One can evaluate the script first or specialize each gate first:
the resulting Mov matrices even agree literally at good indices. -/
lemma fleet_pilot {s : Script (Fleet J K) X}
    (h : s.All fun _ g => ∀ᶠ i in m.U, (p i).Rated (m.t i) c (g i))
    {i} (k : s.All fun _ g => (p i).Qualified (g i)) :
    hereGL (pilot m p X s.fleet) i = hereGL (s.eval (pilot m p)) i := by
  refine Units.ext ?_
  have hf : ∀ᶠ i in m.U, (p i).Rated (m.t i) (s.gates.length * c) (s.fleet i) := by
    filter_upwards [eventually_all.mpr h] with i hi using rated_fleet hi
  exact (pilot_spec hf (qualified_fleet k)).2.1.trans (traces_pilot h k).2.1.symm

lemma eventually_fleet_pilot {s : Script (Fleet J K) X}
    (h : s.All fun _ g => ∀ᶠ i in m.U, (p i).Rated (m.t i) c (g i)) :
    ∀ᶠ i in m.U, (pilot m p X s.fleet).mat i = (s.eval (pilot m p)).mat i := by
  filter_upwards [eventually_all.mpr h] with i hi using
    congrArg Units.val (fleet_pilot h (hi.imp fun _ _ k => k.qualified))

end

end Script

open Filter OAI.NumberTheory.Transcendence.Schanuel.Presentation

lemma pilot_on {ι : Type} {X : Reg ι} {m : ValuedScale ι} [CompleteSpace m.fire.Top]
    {p : ι → Port J K m.fire} {g : Fleet J K X} {c : ℝ}
    (h : ∀ᶠ i in m.U, (p i).Rated (m.t i) c (g i)) :
    (∀ᶠ i in m.U, m.fire.On ((pilot m p X g).mat i) (Real.exp (c / m.t i))) ∧
      (∀ᶠ i in m.U, m.fire.On ((pilot m p X g).back i) (Real.exp (c / m.t i))) :=
  ⟨h.mono fun _ k => by
      rw [← hereGL_val, (pilot_spec h k.qualified).2.1]
      exact k.1.cost,
    h.mono fun _ k => by
      rw [← hereGL_inv_val, (pilot_spec h k.qualified).2.2]
      exact k.2.cost⟩

namespace ScoredGateTerm

variable {ι : Type} {X : Reg ι}
variable [OperatorBounds] (C : PriceSystem ι) (p : ι → Port J K C.fire) (b : Cable X)

/-- Action at a leaf. -/
abbrev start (g : Fleet J K X) :=
  (pilot C.mood p _ g).act C (b.eval C)

/-- Value of one summand. -/
abbrev sem (s : ScoredGateTerm J K X) :=
  s.play C.U (start C p b)

end ScoredGateTerm

end OAI.NumberTheory.Transcendence.VolumeComparison
