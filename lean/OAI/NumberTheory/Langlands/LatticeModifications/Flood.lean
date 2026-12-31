module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wring
import OAI.NumberTheory.Langlands.LatticeModifications.TeichIso

/-! Digits in a jet lift. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space _root_.OAI.NumberTheory.Langlands.Witt
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l u : ℕ} {A B : CommAlgCat.{0} k}

namespace Depth

variable [Finite E] {m : ℕ∞}

/-- Postcompose a jet by a gauge. -/
private def post (g : ghostGauge p k n E A) (j : isoJet p k n E m A) :=
  follow j (ofGauge m _ g) (src_ofGauge ..).symm

private lemma map_post (g : ghostGauge p k n E A) (j : isoJet p k n E m A) (φ : A ⟶ B) :
    (isoJet ..).map φ (post g j) =
      post ((ghostGauge ..).map φ g) ((isoJet ..).map φ j) := by
  simp only [post,map_follow,map_ofGauge, ← Hom.naturality]

private lemma undo (g : ghostGauge p k n E A) (j : isoJet p k n E m A) :
    post g⁻¹ (post g j) = j := by
  refine ZariskiSep.eq_of_locEq ((locally_gauge j).mono ?_)
  rintro B φ ⟨_,_,e⟩
  rw [map_post,map_post,← e,Gr.base_inv]
  simp only [post, follow_ofGauge, inv_mul_cancel_left]

private lemma lower_post {m'} (e : m' ≤ m) (g : ghostGauge p k n E A) (j : isoJet p k n E m A) :
    (isoJet.lower e).app (post g j) = post g ((isoJet.lower e).app j) := by
  refine ZariskiSep.eq_of_locEq ((locally_gauge j).mono ?_)
  rintro B φ ⟨_,_,w⟩
  rw [← Hom.naturality,map_post,map_post,← Hom.naturality,←w]
  simp only [post, follow_ofGauge,lower_ofGauge]


variable [PerfectRing A p]

omit [Finite E] in
private lemma trunc_bij : Function.Bijective
    (fun x : teich p k n E u A => Gauge.trunc u (teich.emitGauge x)) :=
  (PerfectEquiv.proj p (jet p k n E u) A).comp
    (PerfectEquiv.of_isIso p (teich.emit p k n E u u) A)

lemma shot_inj (g : Gauge n E (Laurent p A)) {x y : teich p k n E u A}
    (h : shot u (g * float x) = shot u (g * float y)) : x = y := by
  have := shot_mul g⁻¹ h
  rw [inv_mul_cancel_left,inv_mul_cancel_left,float,float,shot_witt,shot_witt,wjet_eq] at this
  exact trunc_bij.injective this

lemma low_shot (e : (t : ℕ∞) ≤ u)
    (g : Gauge n E (Laurent p A)) {x : teich p k n E u A} (hx : Wring.Blank t x) :
    (isoJet.lower e).app (shot u (g * float x)) = shot t g := by
  have := shot_mul g ((Wring.blank_low (Nat.cast_le.mp e) x).mpr hx)
  rw [mul_one] at this
  exact (lower_ofGauge ..).trans this

private lemma post_shot (g h : Gauge n E (Laurent p A)) :
    post (ghostGauge.rat g) (shot m h) = shot m (g*h) := by
  simp only [post,shot,map_mul,follow_ofGauge]


lemma high_shot (e : (t : ℕ∞) ≤ u) (ht : 0 < t) {g : Gauge n E (Laurent p A)}
    {j : isoJet p k n E u A} (hj : (isoJet.lower e).app j = shot t g) :
    ∃ x : teich p k n E u A, Wring.Blank t x ∧ shot u (g*float x) = j := by
  let i := post (ghostGauge.rat g⁻¹) j
  have w : (isoJet.lower e).app i = shot t 1 := by
    rw [lower_post,hj,post_shot,inv_mul_cancel]
  obtain ⟨z,hz⟩ := exists_wjet (j := i) ((Nat.cast_pos.mpr ht).trans_le e)
    (by rw [← src_lower_app _ e,w,shot,src_ofGauge])
    (by rw [← tgt_lower_app _ e,w,shot,tgt_ofGauge,map_one,Gr.Ac.one_act])
  obtain ⟨x,hx⟩ := trunc_bij.surjective (Gauge.trunc u z)
  have hr : shot u (float x) = i := by
    rw [float,shot_witt,← hz,wjet_eq]; exact hx
  refine ⟨x,(Wring.blank_low (Nat.cast_le.mp e) _).mp ?_,?_⟩
  · rw [← hr,shot,lower_ofGauge] at w
    exact w
  · rw [← post_shot,hr]
    convert undo (ghostGauge.rat g⁻¹) j using 2
    rw [map_inv,inv_inv]

end Depth
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
