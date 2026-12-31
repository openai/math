module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Kick
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RiderWash
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle.NozzleDim

/-! # Geometry of a nudge specialization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}

namespace Nudged

variable [NeZero O.level] {U : UFrame ℕ} {T : TwoStage F U}
    {i : Fin d} {a : Pulse H i.isLt.le}
    {x : Rider W ct ℓ a.toFace} {y : ℕ → Rider W ct ℓ a.toFace}
    (h : Nudged (i := i) a x y)
    (t : SprayTip T (p := a.toFace) (fun n => (y n).lift))

include h

lemma lift_eq (n) : (y n).lift ≫ F.red = x.lift ≫ F.red := by
  ext b; exact DFunLike.congr_fun (h.red n) _

lemma specializes : point t.z ⊥ ⤳ point x.root.pt ⊥ :=
  t.shadow x h.lift_eq

open scoped Ultra
local notation "σ'" => TwoStage.stub T (fun n => Rider.lift (y n))

variable (T) in
lemma var_free (hu : U.f ≤ Filter.atTop) (r : R.k) :
    σ' (a.extra a.vane) ≠ algebraMap _ _ r :=
  T.drip_nonconstant (a := fun n => (y n).lift _) (c := x.lift _)
    (h.varied.mono_left hu)
    (fun n => ConcreteCategory.congr_hom (h.lift_eq n) _) r


variable (T) in
lemma fixed_stub (e) (ne : e ≠ some (.inr a.vane)) :
    σ' (a.coords e) = algebraMap _ _ (x.red (a.coords e)) :=
  T.stub_const (c := x.lift _) fun n => Subtype.ext (h.fixed n e ne)

open Order

variable (T) in
lemma coheight (hu : U.f ≤ Filter.atTop) : coheight (primeMap σ' ⊥) = 1 := by
  refine le_antisymm (a.spray.coheight_one (some (.inr a.vane)) _
    (fun e ne => ⟨_,h.fixed_stub T e ne⟩)) ?_
  let b := a.extra a.vane
  have lt : primeMap σ' ⊥ < primeMap σ' (primeMap T.oL ⊥) := by
    refine lt_of_le_not_ge (fun _ e => (show ⊥ ≤ primeMap T.oL ⊥ from bot_le) e) fun ge => ?_
    let c : R.k := x.red b
    have m : b - algebraMap R.k _ c ∈ (primeMap σ' (primeMap T.oL ⊥)).asIdeal := by
      change (σ' ≫ T.oL).hom _ = 0
      rw [T.oL_stub _ _ h.lift_eq,map_sub,AlgHom.commutes]
      exact sub_self _
    have : (σ').hom _ = 0 := ge m
    rw [map_sub,AlgHom.commutes,sub_eq_zero] at this
    exact h.var_free T hu c this
  exact (le_add_self).trans (coheight_add_one_le lt)

lemma dim [ChartDimAPI R.k] (v : Y.Firm d) (hu : U.f ≤ Filter.atTop) :
    dimCl (point t.z ⊥) = 1 := by
  rw [← a.coheight v (primeMap σ' ⊥),h.coheight T hu]
  rw [ptMap_point,←t.eq]
  exact point_map ..


open Shape
local notation "Raw" => ptMap (dataMap Y) (ptMap Y.spIncl (point t.z ⊥))

lemma wing_const :
    ∃ z, ptMap (wing a.aim) Raw = bpt z := by
  let f := x.lift ≫ F.red
  let g := f ≫ fromBase T.AO
  let j := dataMap Y ≫ wing a.aim
  have e : j.app (a.point σ') = j.app (a.point g) := by
    funext i
    have : PerfectRing T.AO R.p := inferInstanceAs (PerfectRing T.O R.p)
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p _)).injective
    refine (feathers_map a.aim a.toPane σ' i).symm.trans
      (Eq.trans ?_ (feathers_map a.aim a.toPane g i))
    obtain ⟨w,ne,p⟩ := a.picks i
    rw [←p]
    exact h.fixed_stub T (some (.inr w)) (by simpa)
  refine ⟨(ptIso _).hom ≫ ofPoint (j.app (a.point f)),?_⟩
  rw [←ptMap_comp,ptMap_point,←t.eq,ptMap_point,e,bpt_comp,ptMap_ofPoint]
  change point (j.app (Y.space.map (f ≫ _) _)) _ = _
  rw [Y.space.map_comp,j.naturality,point_map]
  exact congrArg _ (Subsingleton.elim ..)

lemma thin :
    ∀ c, (S.gd O.level).Stable c → Raw ∈ c →
      (∀ w ∈ c, dimCl w ≤ Fintype.card (S.Wing O.level)) → dimCl Raw = 0 := by
  obtain ⟨z,e⟩ := h.wing_const t
  exact a.lean _ h.reach _ (((h.specializes t).map
    (continuous_ptMap _)).map (continuous_ptMap _)) z e

end Nudged
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
