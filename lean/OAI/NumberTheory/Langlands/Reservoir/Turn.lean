module
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
public import OAI.NumberTheory.Langlands.Reservoir.Astern
public import OAI.NumberTheory.Langlands.Reservoir.Yard
public import OAI.NumberTheory.Langlands.Reservoir.Fed.AqueductRate

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT DG Filter
variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open _root_.CategoryTheory

open Depths Bench Thread
variable [Serre.Available.{0}] [Brew] {v : Skiff I D} (x : v.Trim H)
local notation "B" => H.st.U.brew R.P



variable [Db.Law] {E : DGCat.{0}} [Stable E] {w : Width}
  {y : (H.grove.seeds eff).Rep E.Obj} (r : Rivet y)
  (k : H.Oar) (s : Sails w y) {Q : Price E.triCat} {p : ℝ} {z : ℂ} {K : ℝ}
  (u : Fed (s.feed k (x.base eff)) Q p z)

/-- Upcast, bundled additive. -/
private def up (A : Ac.{0}) [Abel A] [QLinear A] : AF A (Db A).triCat.ac where
  obj X := (Db.up A).obj X
  map f := (Db.up A).map f.cat
  map_aid _ := (Db.up A).map_id _
  map_seq f g := (Db.up A).map_comp f.cat g.cat
  map_add f g := (Db.up A).map_add (f := f.cat) (g := g.cat)

omit [Serre.Available] [Db.Law] [Brew] in
private theorem patch {C : Type} [SmallCategory C] {x x' x'' y y' y'' : C}
    {a : x ≅ x'} {b : y ≅ y'} {c : x ≅ x''} {d : y ≅ y''}
    {f : x ⟶ y} {g : x' ⟶ y'} {i : x'' ⟶ y''}
    (h : f ≫ b.hom = a.hom ≫ g) (k : f ≫ d.hom = c.hom ≫ i) :
    g ≫ (b.symm ≪≫ d).hom = (a.symm ≪≫ c).hom ≫ i := by
  rw [← cancel_epi a.hom, ← Category.assoc, ← h]
  simpa using k

open Real
/-- The L part of the static frame, at an admissible price. -/
def astern
    (tiny : ∀ X, Q.Icc (-1/8) (1/8) (y.obj (Hedge.loaded (x.base eff) X)))
    (hc : turnRe 0 z ≤ cos (π * (1/8)) * K) :
    Astern x k y w Q K where
  L := ((up (basin U R.P w)).seq u.L.exact.af : AF (Win (B).C w) _)
  short h := u.L.exact ((Db.Law.seed (basin U R.P w)).short h)
  narrow X := u.up_icc tiny X
  mass X := by
    let A := Aperture.normalize (B).C w X
    have hA := u.up_icc tiny A
    rw [show -1/8 = (0 : ℝ) - 1/8 by ring] at hA
    conv at hA => arg 3; rw [← zero_add (1/8:ℝ)]
    have g := Q.cos_mul_mass_le (p := 0) (d := 1/8) (by norm_num)
      hA
    erw [u.up_charge A, turnRe_smul, Aperture.normalize_len] at g
    apply le_of_mul_le_mul_left _ (show 0 < cos (π * (1/8)) from cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    refine g.trans ((mul_le_mul_of_nonneg_left hc
      (div_nonneg ((len (Win (B).C w)).nonneg X) w.2.le)).trans ?_)
    exact le_of_eq (by ring)
  seat X := (u.streamIso X).symm ≪≫ x.unloaded k.clear r X
  line X Y f := by
    have n := u.stream_nat X Y f
    have j := x.unloaded_load k.clear r X Y _ (k.secure f)

    exact patch n j

end OAI.NumberTheory.Langlands.Reservoir
