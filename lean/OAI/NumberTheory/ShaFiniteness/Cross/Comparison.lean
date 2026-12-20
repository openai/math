module

public import OAI.NumberTheory.ShaFiniteness.Cross.Sweep

/-!
# Comparison under integral symmetries
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Sweep
open OAI.NumberTheory.HeckeWeil.AR WC Stage Stage.Obj Function

variable {V : Type} {wt : V → ℝ} {W : WC wt} {n : ℕ}
    {S : W.Face} {D : W.Bundle} {B : Fin (n+1) → W.Bundle}
    (A : Sweep S D B)

structure Symmetry (s : S.obj ⟶ₒ S.obj) (p : D.obj ⟶ₒ D.obj)
    (b : ∀ j, (B j).obj ⟶ₒ (B j).obj) : Prop where
  inj_s : Injective s
  inj_p : Injective p
  inj_b : ∀ j, Injective (b j)
  slot (j) : (A.slot j).Integral (A.slot j) s
  digit : D.Integral D p
  sections (j) : (B j).Integral (B j) (b j)
  ev_comm (j) : (A.ev j).comp (b j) = s.comp (A.ev j)
  digit_comm (i : Fin n) : (A.digit i).comp (b i.castSucc) = p.comp (A.digit i)

namespace Symmetry
variable {A} [W.Sound] {s p b} (h : A.Symmetry s p b)
    (v : V) {d : ℝ} (hd : 0 ≤ d)
include h hd

theorem out (M) (i : Fin n) :
    (A.bar v hd).out i (S.trace v d (s.map M)) =
    (h.digit.barArrow v d).map ((A.bar v hd).out i (S.trace v d M)) := by
  let j := i.castSucc
  let σ : S.bar v d ⟶ₒ S.bar v d := (h.slot j).barArrow v d
  let β := (h.sections j).barArrow v d
  have e : σ.map (S.trace v d M) = S.trace v d (s.map M) :=
    ((h.slot j).barArrow_endo h.inj_s v hd).2 M
  have is : Injective σ := ((h.slot j).barArrow_endo h.inj_s v hd).1.1
  have sb : Surjective β := ((h.sections j).barArrow_endo (h.inj_b j) v hd).1.2
  have ev : ((A.bar v hd).ev i.castSucc).comp β = σ.comp ((A.bar v hd).ev i.castSucc) :=
    (h.sections j).barArrow_square (A.integral_ev j) (A.integral_ev j) (h.slot j)
      (h.ev_comm j) v d
  have ep : ((A.bar v hd).digit i).comp β =
      (h.digit.barArrow v d).comp ((A.bar v hd).digit i) :=
    (h.sections j).barArrow_square (A.integral_digit i) (A.integral_digit i) h.digit
      (h.digit_comm i) v d
  rw [← e, Scan.out, ← Hom.map_comap_eq sb is ev, ← Hom.comp_map, ep, Hom.comp_map]
  rfl

/-- Discrepancy of outputs on a bar, with a symmetry. The charges are unchanged. -/
theorem comparison {M N m k}
    (hm : A.Schedule M m) (hk : A.Schedule N k)
    (hM : (A.bar v hd).Stable (S.trace v d (s.map M)))
    (hN : (A.bar v hd).Stable (S.trace v d N)) :
    ∑ i, dist (D.trace v d (p.map (A.output m i))) (D.trace v d (A.output k i)) ≤
      dist (S.trace v d (s.map M)) (S.trace v d N) +
        A.charge M m v hd + A.charge N k v hd := by
  have hs : len (S.trace v d (s.map M)) = len (S.trace v d M) := by
    have el X : len (S.trace v d X) = len X * d := (A.slot 0).len_trace v hd X
    rw [el, el, Hom.len_map_of_injective h.inj_s]
  obtain ⟨⟨hi,_⟩,ep⟩ := h.digit.barArrow_endo h.inj_p v hd
  let f i := D.trace v d (p.map (A.output m i))
  have hf : (∑ i, len (f i)) = (A.bar v hd).ideal (S.trace v d (s.map M)) := by
    simp only [f, ← ep, Hom.len_map_of_injective hi, hm.sum_len_trace v hd]
    rw [Scan.ideal, Scan.ideal, hs]
  have pen : (A.bar v hd).penalty (S.trace v d (s.map M)) f = A.charge M m v hd := by
    simp only [Scan.penalty, f, charge, ← ep, h.out v hd M, Hom.gap_map_eq hi]
  rw [← pen]
  exact (A.bar v hd).compare hM hN hf (hk.sum_len_trace v hd)

end Symmetry
end OAI.NumberTheory.ShaFiniteness.Cross.Sweep
