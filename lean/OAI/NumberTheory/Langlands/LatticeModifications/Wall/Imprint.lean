module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.UFrame.SpaceUltra
import OAI.NumberTheory.Langlands.VClosed.VClosedImage

/-!
# Infinitely deep approximation

For uniformity over frames (with fixed field). Quotient the
ultrapower of the unit ball ring by the ideal of infinitesimal elements.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open scoped Ultra
open CategoryTheory Filter Function

variable {I : Type} {G : Ground} (F : FieldOver G) (U : UFrame I)

structure Imprint where
  S : G.Alg
  send : U.up F.ring ⟶ S
  surj : Surjective send
  vc : VClosed S
  trace : S ⟶ U.up G.home
  loc : IsLocalHom trace.hom
  square : send ≫ trace = U.upMap F.red
  kills (x : I → unitBall F.K) :
    send (U.cls x) = 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ‖x i‖ < ε

namespace Imprint

variable {F U} (M : Imprint F U)

instance : IsDomain M.S := M.vc.domain

instance : PerfectRing M.S G.p := by
  have := charP_of_injective_algebraMap (algebraMap G.k M.S).injective G.p
  exact M.vc.perfect _

lemma sees (t : unitBall F.K) (ht : t ≠ 0) : M.send (U.std t) ≠ 0 := by
  intro h
  obtain ⟨_,hh⟩ := ((M.kills (fun _ => t)).mp h ‖t‖ (norm_pos_iff.mpr ht)).exists
  exact lt_irrefl _ hh

end Imprint
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

end

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open scoped Ultra
open CategoryTheory Filter Function
open scoped RingTheory

variable {I : Type} {G : Ground} (F : FieldOver G) (U : UFrame I)

public lemma imprint_exists : Nonempty (Imprint F U) := by
  let J : Ideal (F.V U) := {
    carrier := { x | ∀ ε : ℝ, 0 < ε → U.Pred (fun _ a => ‖a‖ < ε) x }
    add_mem' := by
      intro a b ha hb ε hε
      have h₁ := ha ε hε
      have h₂ := hb ε hε
      ultra [h₁,h₂] with i u v
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt u v)
    zero_mem' := by
      intro ε hε
      ultra with i
      simpa
    smul_mem' := by
      intro a b hb ε hε
      rw [smul_eq_mul]
      have h := hb ε hε
      ultra [h] with i u
      exact (norm_mul_le ..).trans_lt
        ((mul_le_of_le_one_left (norm_nonneg _) (a.rep i).property).trans_lt u) }
  have : J.IsPrime := by
    constructor
    · rw [Ideal.ne_top_iff_one]
      intro h
      have := h 1 one_pos
      refine (show ¬ U.Pred _ _ from ?_) this; ultra with i; simp
    · intro a b h
      contrapose! h
      obtain ⟨ha,hb⟩ := h
      simp only [J,Submodule.mem_mk,AddSubmonoid.mem_mk,AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, not_forall] at ha hb
      obtain ⟨r,hr,hu⟩ := ha
      obtain ⟨s,hs,hv⟩ := hb
      intro hm
      have := hm _ (mul_pos hr hs)
      refine (show ¬ U.Pred _ _ from ?_) this
      ultra [hu,hv] with i u v
      intro w
      refine w.not_ge ((mul_le_mul (le_of_not_gt u) (le_of_not_gt v) hs.le (norm_nonneg _)).trans ?_)
      exact (norm_mul (a.rep i).val (b.rep i).val).symm.le
  let π := Ideal.Quotient.mkₐ G.k J
  let r := Ideal.Quotient.liftₐ J (F.vRes U) (by
    intro x hx
    have := hx 1 one_pos
    ultra [this] with i h
    exact F.residue_eq_zero.mpr h)
  refine ⟨{
    S := CommAlgCat.of _ (F.V U ⧸ J)
    send := CommAlgCat.ofHom π
    surj := Ideal.Quotient.mk_surjective
    vc := (F.v_vClosed U).image π.toRingHom Ideal.Quotient.mk_surjective
    trace := CommAlgCat.ofHom r
    loc := ?_
    square := rfl
    kills := fun _ => Ideal.Quotient.eq_zero_iff_mem }⟩
  constructor
  intro x h
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ((isUnit_map_iff (F.vRes U) x).mp h).map π

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
