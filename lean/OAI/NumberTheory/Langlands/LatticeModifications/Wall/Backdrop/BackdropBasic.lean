module

public import OAI.NumberTheory.Langlands.Backdrop

/-!
# Background order support and boundedness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop

open AlgebraicGeometry.Langlands

open Filter _root_.OAI.NumberTheory.Langlands.Witt Shape

variable {R : Roster} {S : Shape R} {D : CFF.FunctionField R.k} {T : Finset D.Places}
  (b : Backdrop S D T)

lemma adapter_unique (i w) {g}
    (hg : (b.satGen w i.1).post i.2 * Gauge.laurent g = (b.generic i.1).post i.2) :
    g = b.adapter i w :=
  Gauge.laurent_injective (mul_left_cancel (hg.trans (b.adapter_spec i w).symm))

lemma adapter_off {w} (hw : w ∉ T) (i) : b.adapter i w = 1 := by
  symm
  apply b.adapter_unique
  rw [map_one, mul_one, show b.satGen w = b.generic from b.off w hw]

lemma exists_bounded : ∃ m, b.Bounded m := by
  have : ∀ᶠ m in atTop, ∀ i, (b.generic.close i).Bounded m :=
    eventually_all.mpr fun i => eventually_atTop.mpr
      ((b.generic.close i).exists_bounded.imp fun _ h _ => h.weaken)
  exact this.exists

lemma order_off {w} (hw : w ∉ T) (i) : b.order i w = 0 := by
  rw [order, b.adapter_off hw]
  unfold Step.lowMinor
  dsimp only
  rw [map_one, Pi.one_apply, Matrix.submatrix_one _ Subtype.val_injective, Matrix.det_one, map_one]
  simpa using D.ord_pow w 1 0

lemma bounded_of_generic {x : S.Score D.Generic}
    (he : b.generic.strings = x.strings)
    {m} (hx : ∀ i, (x.close i).Bounded m) : b.Bounded m := by
  intro i
  have hlat := congrArg (fun z => (z i).lat (Fin.last _)) he.symm
  change (x i).string.lat _ = (b.generic i).string.lat _ at hlat
  rw [Tags.Framed.string_lat, Tags.Framed.string_lat, ← Tags.Framed.mk_close,
    ← Tags.Framed.mk_close] at hlat
  obtain ⟨a,ha⟩ := Coset.mk_eq_mk.mp hlat
  change Gauge.Bounded (b.generic i).close m
  rw [← ha]
  simpa only [Score.close,add_zero] using (hx i).mul (Gauge.bounded_laurent a)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Backdrop
