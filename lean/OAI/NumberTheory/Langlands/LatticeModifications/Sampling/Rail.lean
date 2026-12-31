module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Rider.Ride

/-! # Flat rides along an axis -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}

namespace Rider
variable {p : Face H} (x : Rider W ct ℓ p)

abbrev val (b : p.A) : F.K := (x.lift b : unitBall F.K).1

lemma val_le (b : p.A) : ‖x.val b‖ ≤ 1 := (x.lift b).2

def red : p.A →ₐ[R.k] R.k := (x.lift ≫ F.red).hom

lemma lt (b) : ‖x.val b - algebraMap R.k F.K (x.red b)‖ < 1 :=
  F.residue_eq.mp (show F.residue (x.lift b) = _ from rfl)

def map : p.A →ₐ[R.k] F.K :=
  (IsScalarTower.toAlgHom R.k (unitBall F.K) F.K).comp x.lift.hom

variable (J : Fount F) (w : p.A →ₐ[R.k] J.B)

private lemma poured (b) :
    ‖algebraMap R.k J.B (x.red b) - algebraMap F.K J.B (x.val b)‖ < 1 := by
  rw [norm_sub_rev,IsScalarTower.algebraMap_apply R.k F.K J.B,
    ← map_sub,norm_algebraMap,norm_one,mul_one]
  exact x.lt _


lemma follow_raw [MulAction R.JAll X] [NeZero O.level] (hw : W.Valid)
    (center : ∀ b, J.ev (w b) = x.val b)
    (time : w p.clock = algebraMap F.K J.B (x.val p.clock))
    (close : ∀ b, ‖w b - algebraMap R.k J.B (x.red b)‖ < 1) :
    ∃ r : x.Ride J, ∀ z, (x.Knits (r.seat z) ∧ (r.seat z).red = x.red) ∧
      ∀ b, (r.seat z).val b = (F.eval z).app (w b) := by
  have bound (b) : ‖w b‖ ≤ 1 := by
    rw [← sub_add_cancel (w b) (algebraMap _ _ (x.red b))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (close b).le (J.Q.norm_constant_le _))
  let y₀ : p.A →+* J.cup := w.toRingHom.codRestrict (unitBall J.B) bound
  let y : p.A ⟶ J.cup := CommAlgCat.ofHom { y₀ with
    commutes' := fun a => J.Q.intoPool_injective (by
      change w _ = J.Q.intoPool _
      rw [w.commutes]
      exact (J.Q.intoPool.hom.commutes a).symm) }
  obtain ⟨r,h⟩ := x.follow hw J y
    (by ext b; exact center b)
    (by rw [← x.time]; exact Subtype.ext time)
    (fun b => by
      change ‖w b - algebraMap F.K J.B (x.val b)‖ < 1
      rw [← sub_add_sub_cancel _ (algebraMap _ _ (x.red b))]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (close b) (x.poured J b)))
  refine ⟨r,fun z => ⟨⟨(h z).2,?_⟩,fun b => by rw [val,(h z).1]; rfl⟩⟩
  ext b
  apply F.residue_eq.mpr
  rw [(h z).1]
  change ‖(F.eval z).app (w b) - _‖ < 1
  rw [← AlgHom.map_algebraMap (F.eval z).app (x.red b),← map_sub]
  exact (Ban.norm_eval_le ..).trans_lt (close b)

end Rider

namespace Fount

variable (J : Fount F)

def Slim (f : J.A) (x : F.K) : Prop :=
  J.z f = x ∧ ∃ r < (1 : ℝ), ∀ z : J.Spot, ‖z f - x‖ ≤ r

lemma slim_const (x : F.K) : J.Slim (algebraMap _ _ x) x :=
  ⟨by simp,0,zero_lt_one,by simp⟩

lemma slim_small {f : J.A} {x : F.K} (e : J.z f = x)
    {r : ℝ} (hr : r < 1) (b : ∀ z : J.Spot, ‖z f‖ ≤ r) : J.Slim f x :=
  ⟨e,r,hr,fun z => by
    rw [← e,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (b z) (by rw [norm_neg]; apply b))⟩

abbrev vine := Nozzle.plant F J.A

lemma Slim.bound {J : Fount F} {f : J.A} {x : F.K} (h : J.Slim f x) :
    ‖J.vine f - algebraMap F.K J.B x‖ < 1 := by
  obtain ⟨_,r,l,b⟩ := h
  refine lt_of_le_of_lt ((Ban.norm_le_iff ((norm_nonneg _).trans (b J.z))).mpr ?_) l
  intro z
  change ‖(F.eval z).app (_ - _)‖ ≤ _
  rw [map_sub,AlgHom.commutes,show (F.eval z).app (J.vine f) = z f from Ban.eval_of ..]
  exact b _

end Fount


variable [MulAction R.JAll X] [NeZero O.level]

namespace Axis

variable {j} {lt : j ≤ d} (a : Axis H lt) (x : Rider W ct ℓ a.toFace)
    (hw : W.Valid)
include hw

lemma rail {J : Fount F} (g : Dial O d j → J.A)
    (slim : ∀ u, J.Slim (g u) (x.val (a.coords u)))
    (const : g none = algebraMap F.K _ (x.val a.clock)) :
    ∃ (I : Fount F) (f : J.Cover I) (r : x.Ride I), ∀ z, (x.Knits (r.seat z) ∧ (r.seat z).red = x.red) ∧
      ∀ u, (r.seat z).val (a.coords u) = (z.comp f.map) (g u) := by
  let aim : Nozzle.Aim a.coords J :=
    ⟨x.map, J.vine ∘ g,fun u => (slim u).1.symm.trans (Ban.eval_of ..).symm,
      fun _ => .of_plant _⟩
  obtain ⟨I,f,w,h,c⟩ := a.spray.flat aim x.red x.lt (fun u => by
    rw [← sub_add_sub_cancel _ (algebraMap _ _ (x.val (a.coords u)))]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (slim u).bound ?_)
    rw [norm_sub_rev]; exact x.poured ..)
  obtain ⟨r,e⟩ := x.follow_raw I w hw h.1 (by
    refine (h.2 none).trans ?_
    change f.move (J.vine (g none)) = _
    rw [const,AlgHom.commutes,AlgHom.commutes]) c
  refine ⟨I,f,r,fun z => ⟨(e z).1,fun u => ?_⟩⟩
  rw [(e z).2,coords,h.2]
  change ((F.eval z).comp (F.mapPerf f.map)).app _ = _
  rw [F.eval_mapPerf]; exact Ban.eval_of ..

lemma ride {J : Fount F} (g : Fin j → J.A) (b : Tail O d j → J.A)
    (sg : ∀ i, J.Slim (g i) (x.val (a.wire.head lt i)))
    (sb : ∀ u, J.Slim (b u) (x.val (a.extra u))) :
    ∃ (I : Fount F) (f : J.Cover I) (r : x.Ride I), ∀ z, (x.Knits (r.seat z) ∧ (r.seat z).red = x.red) ∧
      (∀ i, (r.seat z).val (a.wire.head lt i) = (z.comp f.map) (g i)) ∧
      (∀ u, (r.seat z).val (a.extra u) = (z.comp f.map) (b u)) := by
  obtain ⟨I,f,r,h⟩ := a.rail x hw (J := J)
    (wheel (algebraMap _ _ (x.val a.clock)) g b)
    (by
      rintro (_|(i|u))
      · exact J.slim_const _
      · exact sg _
      · exact sb _) rfl
  exact ⟨I,f,r,fun z => ⟨(h z).1,fun i => (h z).2 (some (.inl i)),
    fun u => (h z).2 (some (.inr u))⟩⟩

end Axis
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
