module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullRational
import OAI.NumberTheory.Langlands.LatticeModifications.FrobGauge

/-! Rational transition between two full markers over a perfect test. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X : Space k} {σ : Equiv.Perm E} {w : List (Step n E)}
  {a : ℕ}


variable [Finite E] {A : CommAlgCat.{0} k} [PerfectRing A p]
  {d d' : uBranch p k σ w ⊤ ⊤ A}

lemma ratio (e : (atlas ..).app d = (atlas ..).app d') :
    ∃ j : J p A n σ, ghostGauge.rat j.gauge * (fullMarker ..).app d =
      (fullMarker ..).app d' := by
  let x := (fullMarker ..).app d
  let y := (fullMarker ..).app d'
  let z := y * x⁻¹
  have m := (full_range ((atlas ..).app d) x).mp ⟨d,rfl,rfl⟩
  have l := (full_range ((atlas ..).app d') y).mp ⟨d',rfl,rfl⟩
  rw [e] at m
  have h : z * x = y := inv_mul_cancel_right ..
  have c := m.2.symm.map (latSpace.shrinkHom_ghost z)
  rw [← Gr.Ac.mul_act, h] at c
  obtain ⟨j,r⟩ := (ghostGauge.commens_iff z).mp (c.trans l.2)
  have f : Gauge.F σ j = j := by
    apply ghostGauge.rat_injective
    rw [ghostGauge.rat_F, r]
    apply (mul_left_inj x).mp
    rw [h, l.1]
    conv => lhs; arg 2; rw [m.1]
    unfold fx
    rw [← mul_assoc, ← (ghostGauge.isHom_F ..).mul, h]
  exact ⟨J.mk j f, by change ghostGauge.rat j * x = y; rwa [r]⟩

lemma result_ratio
    (e : (atlas ..).app d = (atlas ..).app d')
    (j : J p k n σ) (h : J.point A j * (fullMarker ..).app d = (fullMarker ..).app d') :
    (marked.translate j w).app ((result ..).app d) = (result ..).app d' := by
  have f : fx σ (J.point A j) = J.point A j := by
    rw [J.point_eq]
    let l := J.map (algebraMap k A) j
    change fx σ (ghostGauge.rat l.gauge) = _
    rw [← ghostGauge.rat_F, show Gauge.F σ l.gauge = l.gauge from J.fixed _]
    rfl
  apply Subtype.ext
  change (chain.ghostAc ..).act (J.point A j) d.1.2.1.1 = d'.1.2.1.1
  change d.1.1 = d'.1.1 at e
  rw [(full_witness d).path, (full_witness d').path, ← h, e]
  unfold fx at f
  rw [fx, fx, (ghostGauge.isHom_F ..).mul, f, Gr.Ac.mul_act]

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
