module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Admissibility
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Basic
public import OAI.Analysis.PermutationMatrix

/-!
# Matrix isomorphisms under composition and tensor product
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Matrix
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

open Circuit

/-- Thermal parameters needed to say what the gates are. -/
structure ThermalScale (ι : Type) where
  U : Ultrafilter ι
  temp : ι → ℝ
  eps : ι → ℝ
  eps_pos : ∀ i, 0 < eps i
  eps_lim : Tendsto eps U (𝓝 0)
  temp_le : ∀ i, temp i ≤ eps i
  temp_pos : ∀ i, 0 < temp i

variable {ι : Type}

structure ThermalReg (w : ThermalScale ι) extends Reg ι

abbrev Reg.post (X : Reg ι) (w : ThermalScale ι) : ThermalReg w := ⟨X⟩

variable {w : ThermalScale ι}

instance : CoeFun (ThermalReg w) (fun _ => ι → Type) := ⟨fun X => X.idx⟩
instance : CoeOut (ThermalReg w) (Reg ι) := ⟨ThermalReg.toReg⟩

abbrev ThermalReg.mkOf (w : ThermalScale ι) (X : ι → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] : ThermalReg w :=
  (Reg.mkOf X).post w

abbrev ThermalReg.const (w : ThermalScale ι) (X : Type)
    [Fintype X] [DecidableEq X] [Nonempty X] : ThermalReg w :=
  (Reg.const _ X).post w

abbrev ThermalReg.prod (X Y : ThermalReg w) : ThermalReg w :=
  (X.toReg.prod Y).post w

structure MatrixIso (X Y : ThermalReg w) where
  mat : Mats Y.toFrame X
  back : Mats X.toFrame Y
  ok : MatrixIso.OK w.U w.temp X Y mat back

namespace MatrixIso

variable {X Y Z V : ThermalReg w}

abbrev ident (X : ThermalReg w) : MatrixIso X X :=
  ⟨fun _ => 1, fun _ => 1, .one (fun i => (w.temp_pos i).le) _⟩

abbrev inv (d : MatrixIso X Y) : MatrixIso Y X :=
  ⟨d.back, d.mat, d.ok.inv⟩

abbrev seq (d : MatrixIso X Y) (e : MatrixIso Y Z) : MatrixIso X Z :=
  ⟨fun i => e.mat i * d.mat i, fun i => d.back i * e.back i, d.ok.seq e.ok⟩

abbrev par (d : MatrixIso X Y) (e : MatrixIso Z V) : MatrixIso (X.prod Z) (Y.prod V) :=
  ⟨fun i => d.mat i ⊗ₖ e.mat i, fun i => d.back i ⊗ₖ e.back i,
   d.ok.par e.ok (fun i => (w.temp_pos i).le)⟩

/-- Gate transporting column vectors along a family of bijections. -/
abbrev perm (e : ∀ i, X i ≃ Y i) : MatrixIso X Y :=
  ⟨fun i => (e i).pmat ℂ, fun i => (e i).symm.pmat ℂ,
   .tight (fun _ => Equiv.pmat_mul_symm _) (fun _ => Equiv.pmat_symm_mul _)
      (.of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun _ => Equiv.norm_pmat_le _))
      (.of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun _ => Equiv.norm_pmat_le _))⟩

@[reducible] instance : GateSystem (ThermalReg w) where
  pair := ThermalReg.prod
  Gate := MatrixIso
  idG := MatrixIso.ident _
  invG := inv
  seq := seq
  par := par
  unitR := .const _ Unit
  leftG := perm fun _ => .punitProd _
  rightG := perm fun _ => .prodPUnit _
  assocG := perm fun _ => .prodAssoc _ _ _
  swapG := perm fun _ => .prodComm _ _

@[simp] lemma forward (d : MatrixIso X Y) (i) : d.mat i * d.back i = 1 := d.ok.forward i
@[simp] lemma backward (d : MatrixIso X Y) (i) : d.back i * d.mat i = 1 := d.ok.backward i

@[ext] lemma ext {d e : MatrixIso X Y} (h : d.mat = e.mat) : d = e := by
  have k : d.back = e.back := by
    funext i
    rw [← Matrix.mul_one (d.back i), ← e.forward i, ← Matrix.mul_assoc,
      ← h, backward, Matrix.one_mul]
  cases d; cases e; congr

@[simp] lemma mat_perm (e : ∀ i, X i ≃ Y i) (i) :
    (perm (X := X) (Y := Y) e).mat i = (e i).pmat ℂ := rfl
@[simp] lemma mat_idG (X : ThermalReg w) (i) : (idG : X ⇝ X).mat i = 1 := rfl
@[simp] lemma mat_seq (d : X ⇝ Y) (e : Y ⇝ Z) (i) :
    (d ⨟ e).mat i = e.mat i * d.mat i := rfl
@[simp] lemma mat_par (d : X ⇝ Y) (e : Z ⇝ V) (i) :
    (d ⨷ e).mat i = d.mat i ⊗ₖ e.mat i := rfl

lemma mat_invG (d : X ⇝ Y) : (invG d).mat = d.back := rfl

@[simp] lemma mat_leftG (X : ThermalReg w) (i) :
    (leftG : _ ⇝ X).mat i = (Equiv.punitProd _).pmat ℂ := rfl

@[simp] lemma mat_rightG (X : ThermalReg w) (i) :
    (rightG : _ ⇝ X).mat i = (Equiv.prodPUnit _).pmat ℂ := rfl

@[simp] lemma mat_swapG (X Y : ThermalReg w) (i) :
    (swapG : X ◇ Y ⇝ _).mat i = (Equiv.prodComm _ _).pmat ℂ := rfl

@[simp] lemma mat_assocG (X Y Z : ThermalReg w) (i) :
    (assocG : (X ◇ Y) ◇ Z ⇝ _).mat i = (Equiv.prodAssoc _ _ _).pmat ℂ := rfl

section Coherence
open OAI.NumberTheory.Transcendence.Groups

instance : Coherent (ThermalReg w) where
  ext {X Y d e} hall := by
    apply ext
    funext i
    let : Wires (fun X : ThermalReg w => X i → ℂ) := {
      run := fun g => (g.mat i).mulVec
      pack := fun x y => vecTensor x y
      vac := 1
      run_id := by intros; simp
      run_inv := by intros; rw [mulVec_mulVec, mat_invG, backward, one_mulVec]
      run_inv' := by intros; rw [mulVec_mulVec, mat_invG, forward, one_mulVec]
      run_seq := by intros; rw [mulVec_mulVec, mat_seq]
      run_par := by intros; rw [mat_par, kronecker_mulVec_vecTensor]
      run_swap := by
        intros; rw [mat_swapG, Equiv.pmat_mulVec]
        ext; exact mul_comm _ _
      run_assoc := by
        intros; rw [mat_assocG, Equiv.pmat_mulVec]
        ext; exact mul_assoc _ _ _
      run_left := by
        intros; rw [mat_leftG, Equiv.pmat_mulVec]
        ext; exact one_mul _
      run_right := by
        intros; rw [mat_rightG, Equiv.pmat_mulVec]
        ext; exact mul_one _
    }
    apply Matrix.ext_of_mulVec_single
    intro j
    refine hall (fun X => X i → ℂ) ?_ (Pi.single j _)

    exact {
      ctx := IsLinearMap ℂ
      self := fun _ => (LinearMap.id).isLinear
      run_ctx := fun g _ h => ((g.mat i).mulVecLin.comp (IsLinearMap.mk' _ h)).isLinear
      pack_left := fun y h => ((vecTensor.flip y).comp (IsLinearMap.mk' _ h)).isLinear
      pack_right := fun y h => ((vecTensor y).comp (IsLinearMap.mk' _ h)).isLinear
      by_pair := by
        intro _ _ _ _ _ hf hg h x
        induction x using vecTensor_induction with
        | tmul x y => exact h x y
        | add u v iu iv => rw [hf.map_add, hg.map_add, iu, iv]
      by_vac := by
        intro A f g hf hg h x
        change f 1 = g 1 at h
        have : x = x () • 1 := by ext ⟨⟩; exact (mul_one _).symm
        rw [this, hf.map_smul, hg.map_smul, h]
    }

end Coherence

/-- Diagonal gate scaling basis states. -/
def dial (X : ThermalReg w) {s} (h : Admissible w.U X.toFrame s) : MatrixIso X X :=
  ⟨_, _, OK.diag h⟩

@[simp] lemma mat_dial (X : ThermalReg w) {s} (h : Admissible w.U X.toFrame s) :
    (dial X h).mat = expDiag w.temp X s := rfl
