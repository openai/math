module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Drift
public import OAI.NumberTheory.Langlands.MeadowOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# The spindle of an invertible-matrix Witt polynomial approximation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


namespace Spindle
open Polynomial

section Ring
variable {A B : Type} [CommRing A] [CommRing B]

def val (x : S.Matrices A) : S.Entry → A :=
  fun ⟨b,e,i,j⟩ ↦ (x.block b e).val i j

theorem val_injective : Function.Injective (val (S := S) (A := A)) := by
  intro x y h
  exact Matrices.ext_block fun b ↦ funext fun e ↦ Units.ext (Matrix.ext fun i j ↦
    congrFun h ⟨b,e,i,j⟩)

theorem val_map (f : A →+* B) (x : S.Matrices A) (i) :
    val (Matrices.map f x) i = f (val x i) := by
  obtain ⟨b,e,i,j⟩ := i
  simp only [val]
  rw [Matrices.block_map]
  rfl

def box (v : S.Entry → A) (b : S.Block) (e : b.Factors) :
    Matrix (Fin b.count) (Fin b.count) A :=
  Matrix.of fun i j ↦ v ⟨b,e,i,j⟩

def stamp (v : S.Entry → A) : A := ∏ b : S.Block, ∏ e, (box v b e).det

theorem map_stamp (f : A →+* B) (v : S.Entry → A) : stamp (f ∘ v) = f (stamp v) := by
  simp only [stamp,map_prod,RingHom.map_det]
  rfl

theorem range_val (v : S.Entry → A) : v ∈ Set.range val ↔ IsUnit (stamp v) := by
  simp only [stamp,IsUnit.prod_iff,Finset.mem_univ,true_implies,
    ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨x,rfl⟩ b e
    exact (x.block b e).isUnit
  · intro h
    refine ⟨Matrices.pack (fun b e ↦ (h b e).unit), ?_⟩
    funext ⟨b,e,i,j⟩
    simp only [val]
    rw [Matrices.block_pack]
    rfl
end Ring

variable {A B : R.Alg}

abbrev Ink (S : Shape R) := S.Entry → WittVector R.p R.k[X]

def inkMap (t : R.Coord A) : WittVector R.p R.k[X] →+* R.Jet ⊤ A :=
  JetRing.of.comp (WittVector.map (aeval t).toRingHom)

theorem inkMap_map (t : R.Coord A) (f : A ⟶ B) (v) :
    R.jetMap ⊤ f (inkMap t v) = inkMap (R.line.map f t) v := by
  simp only [inkMap,Ground.jetMap,RingHom.comp_apply,JetRing.map_of]
  congr 1
  ext
  simp only [WittVector.map_coeff]
  exact (aeval_algHom_apply (core.map R.p f).hom t _).symm

variable (w : Ink S)

def hub : Space R.k where
  obj A := {x : R.line A × S.atlas ⊤ A // val x.2 = inkMap x.1 ∘ w}
  map f x := ⟨(R.line.map f x.val.1,(S.atlas ⊤).map f x.val.2), by
    funext i
    change val (Matrices.map (R.jetMap ⊤ f) x.val.2) i = inkMap _ _
    erw [val_map,x.property,Function.comp_apply,inkMap_map]⟩
  map_id _ := Subtype.ext (Prod.ext (R.line.map_id _) ((S.atlas ⊤).map_id _))
  map_comp _ _ _ := Subtype.ext (Prod.ext (R.line.map_comp ..) ((S.atlas ⊤).map_comp ..))

def time : hub w ⟶ R.line where
  app x := x.val.1
  naturality _ _ := rfl

theorem time_injective : Function.Injective ((time w).app (A := A)) := by
  rintro ⟨⟨t,x⟩,hx⟩ ⟨⟨u,y⟩,hy⟩ (e : t = u)
  subst u
  exact Subtype.ext (Prod.ext rfl (val_injective (hx.trans hy.symm)))

theorem time_range (t : R.Coord A) :
    (∃ x, (time w).app x = t) ↔ IsUnit (aeval t ((stamp w).coeff 0)) := by
  have hh : (∃ x, (time w).app x = t) ↔ inkMap t ∘ w ∈ Set.range val := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,x.property⟩
    · rintro ⟨x,hx⟩
      exact ⟨⟨(t,x),hx⟩,rfl⟩
  rw [hh,range_val,map_stamp,inkMap,RingHom.comp_apply,JetRing.isUnit_of_iff (by simp),
    WittVector.isUnit_iff_coeff_zero,WittVector.map_coeff]
  rfl

theorem time_open : OpenImm (time w) := by
  have aff : IsAffine R.line := by
    let e : R.meadow Unit ≅ R.line := {
      hom := { app := fun x ↦ x (), naturality := fun _ _ ↦ rfl }
      inv := { app := fun x _ ↦ x, naturality := fun _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl
    }
    obtain ⟨K,⟨i⟩⟩ := R.meadow_affine Unit
    exact ⟨K,⟨i ≪≫ e⟩⟩
  refine (aff_open_of_unit _ aff (fun h ↦ time_injective w h) ?_).2
  intro A (t : R.Coord A)
  let d := (stamp w).coeff 0
  refine ⟨core.proj R.p A (aeval t d),fun {B} g ↦ ?_⟩
  have e : aeval (core.map R.p g t) d = core.map R.p g (aeval t d) :=
    aeval_algHom_apply (core.map R.p g).hom t d
  erw [time_range]
  change IsUnit (aeval (core.map R.p g t) d) ↔ _
  rw [e]
  exact Iff.trans (show _ ↔ IsUnit (core.proj R.p B (core.map R.p g (aeval t d))) from
    ⟨fun h ↦ h.map _,core.isUnit_of_proj _⟩)
    (iff_of_eq (congrArg IsUnit (ConcreteCategory.congr_hom (core.map_proj _ g) _)))

theorem unjet_ink (t : R.Coord A) (v) :
    R.unjet A (inkMap t v) =
      WittVector.map (aeval (core.proj R.p A t)).toRingHom v := by
  rw [inkMap,RingHom.comp_apply,R.unjet_of]
  ext
  simp only [WittVector.map_coeff]
  exact (aeval_algHom_apply (core.proj R.p A).hom t _).symm

theorem full_entry (u : hub w A) (i) :
    val (S.full u.val.2) i =
      WittVector.map (aeval (core.proj R.p A ((time w).app u))).toRingHom (w i) := by
  erw [Shape.full,val_map,u.property,Function.comp_apply]
  exact unjet_ink ..

theorem zero (x : S.atlas ⊤ R.home)
    (h : ∀ i, WittVector.map (aeval (0:R.k)).toRingHom (w i) = val (S.full x) i) :
    val x = inkMap (A := R.home) 0 ∘ w := by
  funext i
  apply unjet_bijective.injective
  erw [Function.comp_apply,unjet_ink,map_zero, ← val_map]
  exact (h i).symm


def trail : hub w ×ₛ R.meadow S.Rung ⟶ S.atlas ⊤ where
  app {A} q := (show S.Matrices (R.Jet ⊤ A) from q.1.val.2) *
    (show S.Matrices (R.Jet ⊤ A) from (S.reedRise ⊤).app q.2)
  naturality f q := by
    change _ = Matrices.map (R.jetMap ⊤ f) (_ * _)
    rw [map_mul]
    exact congrArg (fun t : S.Matrices _ ↦ _ * t) ((S.reedRise ⊤).naturality f q.2)

theorem trail_full (u : hub w A) (z : R.meadow S.Rung A) :
    S.full ((trail w).app (u,z)) = S.full u.val.2 * rise (fun i ↦ core.proj R.p _ (z i)) := by
  rw [← S.full_reedRise]
  exact map_mul (Matrices.map (R.unjet A)) _ _

theorem trail_zero (x : S.atlas ⊤ R.home)
    (hx : val x = inkMap (A := R.home) 0 ∘ w)
    (u : hub w A) (z) (hu : (time w).app u = (0 : R.Coord A)) :
    (trail w).app (u,z) = (riser x).app z := by
  let u₀ : hub w R.home := ⟨((0:R.Coord R.home),x),hx⟩
  have e : u = (hub w).map (fromBase A) u₀ := time_injective w (by
    rw [hu, (time w).naturality]
    exact (map_zero (core.map R.p (fromBase A)).hom).symm)
  rw [e]
  rfl

end Spindle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
