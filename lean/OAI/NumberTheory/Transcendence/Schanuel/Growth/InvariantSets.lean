module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.NormalPairs
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.PushPull

/-! Normality commutes with the PP-operation vocabulary. -/

public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open scoped Alphabet

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {x x' : LimitState B X} {y y' : LimitState B Y} {e : ∀ i, X i ≃ Y i}

theorem Normal.relabel (hx : Normal x x') (he : B.QuasiAdditiveEquiv e) :
    Normal (LimitState.relabel e x) (LimitState.relabel e x') := by
  refine hx.preserve _ (fun a b => (D_relabel he a b).le) (fun a b s _ => ?_)
  rw [fee, fee, D_relabel he, ← relabel_shift he, D_relabel he]

theorem normal_relabel (he : B.QuasiAdditiveEquiv e) :
    Normal (relabel e x) (relabel e x') ↔ Normal x x' :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm,
    fun h => h.relabel he⟩

theorem Here.relabel (hx : Here x x') (he : B.QuasiAdditiveEquiv e) :
    Here (LimitState.relabel e x) (LimitState.relabel e x') :=
  ⟨hx.band.relabel he, hx.normal.relabel he⟩

theorem here_relabel (he : B.QuasiAdditiveEquiv e) :
    Here (relabel e x) (relabel e x') ↔ Here x x' :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm,
    fun h => h.relabel he⟩

theorem here_pack : Here (pack x y) (pack x' y') ↔ Here x x' ∧ Here y y' :=
  ⟨fun h =>
    let ⟨hx, hy⟩ := band_pack.mp h.band
    let ⟨nx, ny⟩ := normal_pack.mp h.normal
    ⟨⟨hx, nx⟩, ⟨hy, ny⟩⟩,
   fun h => ⟨h.1.band.pack h.2.band, h.1.normal.pack h.2.normal⟩⟩

variable {f : ∀ i, X i → Y i}

theorem Normal.graphQuotient (hx : Normal x x') (hy : Normal y y') (hf : B.QuasiAdditive f) :
    Normal (LimitState.graphQuotient f x y) (LimitState.graphQuotient f x' y') := by
  rw [graphQuotient_def, graphQuotient_def]
  exact ((hx.pack hy).relabel hf.mix).gradeQuotient .refl

theorem Normal.graphKernel (hx : Normal x x') (hy : Normal y y') (hf : B.QuasiAdditive f) :
    Normal (LimitState.graphKernel f x y) (LimitState.graphKernel f x' y') := by
  rw [graphKernel_def, graphKernel_def]
  exact ((hx.pack hy).relabel hf.mix).gradeKernel .refl

theorem Normal.sup₂ {z z' : LimitState B X} (hx : Normal x x') (hz : Normal z z') :
    Normal (x ⊔ z) (x' ⊔ z') := by
  rw [← graphKernel_id, ← graphKernel_id]
  exact hx.graphKernel hz .id

theorem Normal.inf₂ {z z' : LimitState B X} (hx : Normal x x') (hz : Normal z z') :
    Normal (x ⊓ z) (x' ⊓ z') := by
  rw [← graphQuotient_id, ← graphQuotient_id]
  exact hx.graphQuotient hz .id

theorem Normal.forward (hx : Normal x x') (hf : B.QuasiAdditive f) (s : ℝ) :
    Normal (LimitState.forward f s x) (LimitState.forward f s x') := by
  rw [forward_def, forward_def]
  exact hx.graphQuotient (.refl _) hf

theorem Normal.back (hy : Normal y y') (hf : B.QuasiAdditive f) (s : ℝ) :
    Normal (LimitState.back f s y) (LimitState.back f s y') := by
  rw [back_def, back_def]
  exact (Normal.refl _).graphKernel hy hf

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
