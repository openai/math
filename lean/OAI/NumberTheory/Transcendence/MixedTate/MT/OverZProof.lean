module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.OverZ
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Forms
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
import OAI.NumberTheory.Transcendence.MixedTate.Joint.Full
import OAI.NumberTheory.Transcendence.MixedTate.Joint.KummerBasic
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull
import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants

/-!
# Proof for MT(ℤ)

To track adjacent periods we use operators (`PathSpan` low letters).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT.Brown

open Groups RSys Pred Matrix PathSpan

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {A : TMatrix n} {B : TMatrix m}

namespace Quiet

lemma tate (i : ℤ) : Quiet (.tate i) := by simp [Quiet]

lemma iff_low : Quiet A ↔ ∀ (φ : ℂ →ₗ[ℚ] ℂ) (h), (Op.low φ h).mat A = 0 := by
  constructor
  · intro q φ h
    ext i j
    rw [Op.mat, shiftPart_apply]
    split
    · obtain ⟨r, e⟩ := q i j ‹_›
      rw [Op.raw, map_apply, e, mul_comm, ← Rat.smul_def, map_smul, h, smul_zero]
      rfl
    · rfl
  · intro z i j d
    have hz : tatePeriod * A.unip i j ∈ ℚ ∙ tatePeriod := by
      by_contra ne
      obtain ⟨f, fn, ft⟩ := Submodule.exists_le_ker_of_notMem ne
      let g := Algebra.linearMap ℚ ℂ
      have e : f tatePeriod = 0 := ft (Submodule.mem_span_singleton_self _)
      have h := congr($(z (g ∘ₗ f) (by simp [e])) i j)
      rw [Op.mat_of_shift _ _ d] at h
      exact fn ((algebraMap ℚ ℂ).injective (h.trans (map_zero _).symm))
    obtain ⟨q, h⟩ := Submodule.mem_span_singleton.mp hz
    rw [Rat.smul_def, mul_comm] at h
    exact ⟨q, mul_left_cancel₀ tatePeriod_ne_zero h.symm⟩

lemma natural (o : Op) {f} (hf : A.toSys.IsHom B.toSys f) :
    A.toSys.dR B.toSys f * o.mat A = o.mat B * A.toSys.dR B.toSys f := by
  refine o.natural A B _ f (TMatrix.isHom_iff.mp hf).2 ((A.dR_eq_iff ..).mp rfl).symm ?_ ?_
  · simpa [isRationalPoint_matrix_iff, isRationalPoint_iff, eq_ratCast, eq_comm] using TMatrix.rat_dR_of_isHom hf
  · simpa [isRationalPoint_matrix_iff, isRationalPoint_iff, eq_ratCast, eq_comm] using hf.rat

lemma mono (b : Quiet B) {f} (hf : A.toSys.IsHom B.toSys f)
    (h : Function.Injective f.mulVec) : Quiet A := by
  refine iff_low.mpr fun φ e => ?_
  have n := natural (.low φ e) hf
  rw [iff_low.mp b, Matrix.zero_mul] at n
  apply ext_of_mulVec_single
  intro i
  apply (minj_dR A.toSys B.toSys).mpr h
  rw [mulVec_mulVec, mulVec_mulVec, n, Matrix.mul_zero]

lemma sum (a : Quiet A) (b : Quiet B) : Quiet (A.sum B) := by
  simp only [Quiet, TMatrix.unip_apply] at *
  rintro (i|i) (j|j) d
  · exact a i j d
  · exact ⟨0, (zero_div _).trans (Rat.cast_zero (α := ℂ)).symm⟩
  · exact ⟨0, (zero_div _).trans (Rat.cast_zero (α := ℂ)).symm⟩
  · exact b i j d

lemma tens (a : Quiet A) (b : Quiet B) : Quiet (A.tens B) := by
  refine iff_low.mpr fun φ e => Matrix.ext ?_
  rintro ⟨i, k⟩ ⟨j, l⟩
  simp [Op.tens_mat_apply, iff_low.mp a, iff_low.mp b]

lemma dual (a : Quiet A) : Quiet A.dual := by
  refine iff_low.mpr fun φ e => ?_
  have h : (TMatrix.tate 0).toSys.IsHom (A.dual.tens A).toSys (matCoev n ℂ) := by
    rw [TMatrix.tate_zero_toSys, TMatrix.tens_toSys, TMatrix.dual_toSys]
    exact A.toSys.isHom_matCoev
  have d := (natural (Op.low φ e) h).symm
  rw [iff_low.mp (tate 0), Matrix.mul_zero, TMatrix.tate_zero_toSys, TMatrix.tens_toSys,
    TMatrix.dual_toSys, dR_matCoev] at d
  ext i j
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Op.tens_mat_apply, iff_low.mp a, matCoev, Matrix.one_apply]
    using congr($(d) (i, j) ())

end Quiet

lemma criterion (x : localMT rats (obj A)) : overZ (obj A) ↔ Quiet A := by
  refine ⟨?_, fun q => ⟨x, .of _, A, q, .refl _⟩⟩
  rintro ⟨-, _, M, q, f, h, u⟩
  exact q.mono (h.restrict (show rats ≤ qbar from bot_le) id) u.1

abbrev sysQ := Systems (Forms.s rats)

def Narrow : Pred qbar HT :=
  fun {_} _ _ X => sysQ X ∧ ∃ (i : FI) (M : TMatrix i), Quiet M ∧ X.Isomorphic M.toSys

lemma over_narrow {X : RSys rats HT n} (x : overZ X) : Narrow (wide X) := by
  obtain ⟨x, i, M, q, f, h, u⟩ := x
  exact ⟨Forms.sends bot_le x, i, M, q, f, h.restrict bot_le id, u⟩

private instance : Algebra.IsAlgebraic ℚ rats := isAlg _ bot_le

variable [Ensemble] [ChangeLaw]

lemma narrowClosed : Narrow.TensorClosed := by
  have c : sysQ.TensorClosed := Forms.closed
  refine .of_mono ⟨c.unit, .of Unit, .tate 0, Quiet.tate _, ?_⟩ ?_ ?_ ?_ ?_
  · rw [TMatrix.tate_zero_toSys]; exact .refl _
  · rintro _ _ _ _ _ _ _ _ ⟨x, _, M, a, h⟩ ⟨y, _, N, b, i⟩
    exact ⟨c.sum x y, .of _, M.sum N, a.sum b, by erw [TMatrix.sum_toSys]; exact h.sum i⟩
  · rintro _ _ _ _ _ _ _ _ ⟨x, _, M, a, h⟩ ⟨y, _, N, b, i⟩
    exact ⟨c.tens x y, .of _, M.tens N, a.tens b, by rw [TMatrix.tens_toSys]; exact h.tens i⟩
  · rintro _ _ _ _ ⟨x, j, M, a, h⟩
    exact ⟨c.dual x, j, M.dual, a.dual, by rw [TMatrix.dual_toSys]; exact h.dual⟩
  · rintro _ _ _ _ _ _ _ _ f ⟨y, _, N, b, g, i, u⟩ hf m
    have x := c.mono y hf m
    obtain ⟨j, M, h⟩ := Forms.cover x
    refine ⟨x, j, M, ?_, h.symm⟩
    obtain ⟨_, e, v⟩ := h
    exact b.mono (i.comp (hf.comp e)) (minj_mul u.1 (minj_mul m v.1))

lemma closed : overZ.TensorClosed := by
  let p : Pred rats HT := fun {_} _ _ X => Narrow (wide X)
  have h : overZ = localMT rats ⊓ p := by
    refine le_antisymm ?_ ?_
    · intro _ _ _ _ x; exact ⟨x.1, over_narrow x⟩
    rintro _ _ _ _ ⟨x, y, i, M, q, f, hf, u⟩
    exact ⟨x, i, M, q, f, Forms.lift bot_le (Pred.apply_le (Forms.tall_of_local bot_le) x)
      (Forms.tall_is M) hf, u⟩
  rw [h]
  exact (closed_localMT _).inf (narrowClosed.pre_restrict bot_le id)

lemma narrow : baseZ ≤ Narrow :=
  Pred.generate_le (by rintro _ _ _ _ ⟨_, x, rfl⟩; exact over_narrow x) narrowClosed

lemma tate (i : ℤ) : overZ (obj (.tate i)) := by
  refine ⟨Forms.of_system bot_le ?_, .of _, _, Quiet.tate i, .refl _⟩
  rw [TMatrix.tate_toSys]
  exact Forms.closed.linePow (sharpLens _).tate i

omit [Ensemble] [ChangeLaw] in
lemma trivial_kummer {z} (h : Narrow (kummer z)) : IsKummer (kummer z) kummerIn kummerOut 0 := by
  obtain ⟨-, _, M, q, f, hf, u⟩ := h
  have q : Quiet (.step 0 z) := q.mono hf u.1
  obtain ⟨r, e⟩ := q 0 1 rfl
  rw [TMatrix.unip_apply] at e
  change z / tatePeriod ^ (1:ℤ) = r at e
  rw [_root_.zpow_one, div_eq_iff tatePeriod_ne_zero] at e
  rw [isKummer_iff, sub_zero, Submodule.mem_span_singleton]
  exact ⟨r, by rwa [Rat.smul_def, eq_comm]⟩

omit [Ensemble] [ChangeLaw] in
lemma generated : (kummer 0).GeneratedBy hTate := by
  let M := (TMatrix.tate 1).sum (TMatrix.tate 0)
  let j : Fin 2 ↪ (Unit ⊕ Unit) := ⟨![.inl (), .inr ()], by decide⟩
  have h : (TMatrix.step 0 0).DHom M (TMatrix.insertMatrix j) := by
    refine .insert _ (by intro i; fin_cases i <;> rfl) ?_ ?_
    · intro i k
      fin_cases i <;> fin_cases k <;> simp [M, TMatrix.step_P, TMatrix.sum_P, j, glSum_val]
    · rintro (⟨⟩|⟨⟩) ne
      · exact (ne ⟨0, rfl⟩).elim
      · exact (ne ⟨1, rfl⟩).elim
  refine hTate.tensorClosed_principal.mono ?_ h.isHom (TMatrix.minj_toBet.mpr (TMatrix.insertMatrix_minj j))
  rw [show M = _ from rfl, TMatrix.sum_toSys, TMatrix.tate_one_toSys, TMatrix.tate_zero_toSys]
  exact (GeneratedBy.refl hTate).sum (.unit _)

omit [ChangeLaw] in
lemma ambient : sysQ ≤ IsMixedTate :=
  Arch.systems_le (show (algebraMap qbar ℂ).comp (IntermediateField.inclusion
    (show rats ≤ qbar from bot_le)).toRingHom = _ from rfl)

public theorem assemblyStep_integrality [GeometricGeneric]
    (geo : MTGeo) : Integrality where
  aligned x := by
    obtain ⟨i, M, e⟩ := Pred.apply_le (Forms.tall_of_local bot_le) x
    exact ⟨i, M, e.symm⟩
  criterion := criterion
  ff {a b} _ _ _ _ {X Y} x y f := by
    refine ⟨fun h => ⟨h.rat, h.rat_dR⟩, ?_⟩
    have n : sysQ ((wide X).sum (wide Y)) := Forms.sends bot_le ((closed_localMT _).sum x y)
    have g := geometric_generic.generic (Pred.apply_le (ambient.trans geo) n)
    rw [(Forms.good bot_le).ff x y f, g.isHom_iff]
    exact fun h => ⟨h.1, h.2.weaken bot_le⟩
  closed := closed
  tate := tate
  ambient := narrow.trans (le_trans (by intro _ _ _ _ h; exact h.1) ambient)
  splits y h := by
    have n := Pred.apply_le narrow y
    obtain ⟨-, _, M, _, e⟩ := n
    obtain ⟨z, f, hf, u, i, p⟩ := h.exists_isKummer e
    obtain ⟨g, hg, v, j, q⟩ := trivial_kummer (narrowClosed.iso (Pred.apply_le narrow y) ⟨f, hf, u⟩)
    exact ⟨_, hg.comp hf, mbij_mul v u, by rw [Matrix.mul_assoc, i, j], by rw [← Matrix.mul_assoc, q, p]⟩
  part y L le := by
    refine ⟨.refl _, fun z m => ?_, fun _ _ h _ => h⟩
    obtain ⟨f, hf, u, -⟩ := trivial_kummer (narrowClosed.generatedBy (Pred.apply_le narrow y) (le m))
    exact hTate.tensorClosed_principal.mono generated hf u.1

end OAI.NumberTheory.Transcendence.MixedTate.MT.Brown
