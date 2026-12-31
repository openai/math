module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.AbelEnd
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Pres
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Placing wires in the generic pool
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

public section

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws] {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d} {s : Scores A d.R}
variable {X Y : W.C}


/-- The endomorphism algebra of a wire lands on the pool after
amplification and clear identification in a word. -/
@[expose] def Lands (F : W.Frame d) {X : W.C} (f : W.End X →ₐ[k] d.R) : Prop :=
  ∃ (w : P.Word) (Y : W.C) (e : IsoA (X ⊗ₒ Y) w.obj),
    0 < W.size Y ∧ W.score.Clear e.hom ∧
    ∀ x, f x = F.put w (e.inv ≫ₐ KEnd.hom x ▷ₐ Y ≫ₐ e.hom)

namespace Lands

open CategoryTheory.Langlands

variable {f : W.End X →ₐ[k] d.R}

lemma pos (h : F.Lands f) : 0 < W.size X := by
  obtain ⟨w,Y,i,p,-⟩ := h
  have q := word_pos w
  rw [← W.size_iso i,W.size_tensor] at q
  exact pos_of_mul_pos_left q p.le

lemma pres (h : F.Lands f) (g : F.Good s) :
    W.score.Pres s (W.size X)⁻¹ (fun x => f (KEnd.hom.symm x)) := by
  obtain ⟨w,Y,i,p,hi,hf⟩ := h
  apply (((W.whisker Y p).trans (W.transport hi hi)).trans (g.pres w)).adjust
  · rw [mul_one,← W.size_iso i,W.size_tensor,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
  · intro x
    simp only [hf, RingEquiv.apply_symm_apply]

lemma rank (h : F.Lands f) (g : F.Good s) (x) :
    s.rank (f x) = W.score.rank (KEnd.hom x) / W.size X := by
  simpa [div_eq_mul_inv] using (h.pres g).rank (KEnd.hom x)

lemma injective (h : F.Lands f) (g : F.Good s) [s.Play d] : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr ?_
  intro x hx
  have r := h.rank g x
  rw [hx,s.rank_zero] at r
  have k := W.score.rank_eq_zero.mp ((div_eq_zero_iff.mp r.symm).resolve_right h.pos.ne')
  exact KEnd.hom.injective (by rw [k,map_zero])

lemma embeds (h : F.Lands f) (g : F.Good s) [s.Play d] :
    (W.meter X).Embeds (s.meter k) f where
  rat {x} := (h.pres g).rat_iff (f := KEnd.hom x)
  height {x} hx := ((h.pres g).height (show W.score.rat (KEnd.hom x) from hx)).trans
    (div_eq_mul_inv ..).symm
  unit {x} hx := by
    have r := s.rank_eq_one.mpr hx
    rw [h.rank g,div_eq_one_iff_eq h.pos.ne'] at r
    obtain ⟨i,hi⟩ := W.rank_full r r
    change IsUnit (KEnd.hom x)
    rw [← hi]
    exact (Mor.isUnit_iff _).mpr i.hom_isIso

lemma left {j : W.End (X ⊗ₒ Y) →ₐ[k] d.R}
    (h : F.Lands j) (hy : 0 < W.size Y) : F.Lands (j.comp (KEnd.left W.scalar X Y)) := by
  obtain ⟨w,Z,i,hz,hi,hf⟩ := h
  let a := tAssoc X Y Z
  refine ⟨w,Y ⊗ₒ Z,a.symm.trans i,by rw [W.size_tensor]; exact mul_pos hy hz,
    W.seq.clear (W.clear_inv (W.clear_tAssoc ..)) hi, fun x => ?_⟩
  rw [AlgHom.comp_apply,hf,KEnd.hom_left]
  congr 1
  change _ = (i.inv ≫ₐ a.hom) ≫ₐ KEnd.hom x ▷ₐ (Y ⊗ₒ Z) ≫ₐ a.inv ≫ₐ i.hom
  unfold a
  rw [Mor.seq_assoc i.inv (tAssoc X Y Z).hom,← Mor.seq_assoc (tAssoc X Y Z).hom,
    ← tAssoc_nat₁, Mor.seq_assoc _ (tAssoc X Y Z).hom,IsoA.hom_inv_seq]

lemma conj (h : F.Lands f) {e : IsoA Y X} (he : W.score.Clear e.hom) :
    F.Lands (f.comp (KEnd.conj W.scalar e).toAlgHom) := by
  obtain ⟨w,Z,i,hz,hi,hf⟩ := h
  refine ⟨w,Z,(e.tensor (.refl Z)).trans i,hz,
    W.seq.clear ((W.whisker Z hz).clear he) hi, fun y => ?_⟩
  rw [AlgHom.comp_apply,hf]
  congr 1
  change i.inv ≫ₐ (e.inv ≫ₐ KEnd.hom y ≫ₐ e.hom) ▷ₐ Z ≫ₐ i.hom =
    (i.inv ≫ₐ e.inv ▷ₐ Z) ≫ₐ KEnd.hom y ▷ₐ Z ≫ₐ e.hom ▷ₐ Z ≫ₐ i.hom
  rw [Mor.seq_assoc i.inv,← Mor.seq_assoc (KEnd.hom y ▷ₐ Z),
    ← Mor.seq_assoc (e.inv ▷ₐ Z),← tMap_seq (KEnd.hom y),← tMap_seq]
  simp

lemma right {j : W.End (X ⊗ₒ Y) →ₐ[k] d.R}
    (h : F.Lands j) (hx : 0 < W.size X) : F.Lands (j.comp (KEnd.right W.scalar X Y)) := by
  have e : KEnd.right W.scalar X Y = (KEnd.conj W.scalar (tBraid Y X)).toAlgHom.comp
      (KEnd.left W.scalar Y X) := by
    apply AlgHom.ext
    intro x
    apply KEnd.hom.injective
    change X ◁ₐ KEnd.hom x = (tBraid Y X).inv ≫ₐ KEnd.hom x ▷ₐ X ≫ₐ (tBraid Y X).hom
    rw [tBraid_nat,IsoA.inv_hom_seq]
  rw [e]
  exact (h.conj (W.clear_tBraid Y X)).left hx

lemma of_word (w : P.Word) {f : W.End w.obj →ₐ[k] d.R}
    (h : ∀ x, f x = F.put w (KEnd.hom x)) : F.Lands f := by
  refine ⟨w,_, tRUnit w.obj,by rw [W.size_unit]; exact zero_lt_one, W.clear_tRUnit _,
    fun x => ?_⟩
  rw [tRUnit_nat,IsoA.inv_hom_seq]
  exact h x

end Lands
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
