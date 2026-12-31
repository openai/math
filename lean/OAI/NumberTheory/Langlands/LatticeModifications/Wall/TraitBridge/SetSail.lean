module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.NearLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Adapt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir

/-!
# Lifting polynomial motions on a landing
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

open Crewed ThinPatch

variable {b : TraitPoint S} {Y : Relative O b.backdrop} (Z : Landing Y)

abbrev Landing.lift : O.job.Lift := ⟨_,Z.map⟩

namespace Sail

abbrev wide (S : Shape R) : Precision S := fun _ => some 1
abbrev hull := sway (O := O) 0 (wide S) Z.lift 0
abbrev dst : hull Z ⟶ O.space := rocked ..
abbrev Bay := Dock.Patch b (dst Z)

def flags : Bay Z ⟶ S.inputs where
  app x := (gust 0 (wide S) Z.lift 0).app x.val.1.src
  naturality _ _ := (gust 0 (wide S) Z.lift 0).naturality ..

def raw : Bay Z ⟶ S.inputs := pb.snd .. ≫ b.backdrop.tag

def delta : Bay Z ⟶ S.inputs where
  app x i := (flags Z).app x i - (raw Z).app x i
  naturality f x := by
    rw [(flags Z).naturality,(raw Z).naturality]
    funext i
    exact (map_sub (core.map R.p f).hom ..).symm

def row (i : S.Panel) : S.inputs ⟶ R.line where
  app q := q i
  naturality _ _ := rfl

abbrev offset (i : S.Panel) : Param (Bay Z) :=
  (dial R).over (delta Z ≫ row i)

def zero : pt R.k ⟶ S.inputs := S.zeroInput _

abbrev spot := pb (delta Z) zero
abbrev incl : spot Z ⟶ Bay Z := pb.fst ..

def src : Bay Z ⟶ Z.space where
  app x := x.val.1.src.1
  naturality _ _ := rfl

lemma t_src {A} (x : Bay Z A) :
    (Z.map ≫ O.t).app ((src Z).app x) = b.backdrop.param.app x.val.2 :=
  (O.t_lift ..).symm.trans x.property

def lift : Bay Z ⟶ Y.space := Z.sq.lift (pb.snd ..) (src Z)
  (hom_ext fun _ x => (t_src Z x).symm)

lemma quarter {A} (x : Bay Z A) :
    (Y.map.app ((lift Z).app x)).val = (Z.map.app ((src Z).app x),x.val.2) := by
  apply Prod.ext
  · change (lift Z ≫ Y.map ≫ pb.fst ..).app x = _
    erw [← Z.cart.w,← Category.assoc,lift,Z.sq.lift_snd]
    rfl
  · change (lift Z ≫ Y.base).app x = _
    erw [lift,Z.sq.lift_fst]; rfl

lemma aligned {A} (w : spot Z A) :
    Y.input.app ((lift Z).app w.val.1) = (flags Z).app w.val.1 := by
  rw [← Y.equivariant.inputs]
  change b.backdrop.tag.app (Y.map.app _).val.2 = _
  rw [quarter]
  funext i
  exact (sub_eq_zero.mp (congrFun w.property i)).symm

def engage : spot Z ⟶ Y.gd.arr where
  app w := ⟨(lift Z).app w.val.1,w.val.1.val.1.actor,
    by rw [aligned Z w]; exact w.val.1.val.1.fits⟩
  naturality _ _ := Reframe.Arrow.ext ((lift Z).naturality ..) rfl

lemma fix :
    (engage Z ≫ Y.gd.tgt ≫ Z.leg) ≫ Z.map = incl Z ≫ Dock.dst b (dst Z) := by
  rw [Category.assoc,Category.assoc,Z.cart.w]
  apply hom_ext
  intro A w
  change (Y.map.app (Y.act.act _ _ _)).val.1 = _
  rw [Y.equivariant.act]
  exact O.lift_congr ((Y.equivariant.inputs _).trans (aligned Z w)) rfl
    (congrArg Prod.fst (quarter Z w.val.1))

def cut (sep : Separated Z.map) (aff : IsAffine S.inputs) :
    Collar.Cut (offset Z) (pb.snd Z.map (Dock.dst b (dst Z))) := by
  refine Collar.cutOfLift _ (sep.base (pb.isPullback ..)) (incl Z) ?_ ?_
    (pb.lift _ _ (fix Z)) rfl
  · have e : ClosedImm (zero (S := S)) :=
      .of_comp (.of_isIso (𝟙 _)) aff.qcSepScheme.separated
    exact e.base (pb.isPullback ..).flip
  · intro A h x e
    let := h.toField
    exact ⟨⟨(x,()),funext fun i => dial_zero (e i)⟩,rfl⟩

open Polynomial in
lemma tag (T : Trait S) (N : Precision S) :
    ∃ u : Crewed.Tag 0 (wide S), u.u = T ∧ u.n = N := by
  have t i : X ^ (1:ℕ) ∣ T.q i - 0 := by
    rw [sub_zero,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,T.vanishes]
  have d i : X ^ (1:ℕ) ∣ Precision.power (X : Polynomial R.k) (N i) := by
    cases N i with
    | none => exact dvd_zero _
    | some n => exact pow_dvd_pow X n.pos
  exact ⟨⟨T,N,fun i => (t i).choose,fun i => (d i).choose,
    fun i => (t i).choose_spec,fun i => (d i).choose_spec⟩,rfl,rfl⟩

lemma bound {m : ℕ} (h : Crewed.Deep N (m+1))
    {A} (t : R.Coord A) (e f : S.inputs A) (i : S.Panel) :
    t ^ m ∣ T.nudge N 0 t e i - T.adjust N t f i := by
  rw [← T.nudge_margin N 0,Trait.nudge,Trait.nudge,add_sub_add_left_eq_sub,← mul_sub]
  apply dvd_mul_of_dvd_left
  cases g : N i with
  | none => exact dvd_zero _
  | some n =>
    unfold Ground.relaxed
    rw [← show (R.margin 0 t ^ (R.p ^ (0+1))) ^ m = t ^ m by rw [Ground.margin_pow]]
    rw [← pow_mul]
    apply pow_dvd_pow
    exact Nat.le_sub_one_of_lt (Nat.mul_lt_mul_of_pos_left (h i n g)
      (pow_pos R.prime.out.pos _))

variable (u : Crewed.Tag 0 (wide S))

abbrev lower := Adapt.adapt u 0 Z.lift

lemma near {m : ℕ} (d : Crewed.Deep u.n (m+1))
    {e} (h : Matches b.backdrop u.u u.n e) :
    Collar.Near (Dock.mark b (dst Z)) (offset Z) m
      (Dock.turn b (dst Z) (lower Z u)) := by
  intro A w i
  let x := (Dock.turn b (dst Z) (lower Z u)).app w
  let t : R.Coord A := (Z.map ≫ O.t).app ((src Z).app x)
  have eq : t = b.backdrop.param.app x.val.2 := t_src Z x
  have a : (Dock.mark b (dst Z)).val x = core.proj R.p _ t :=
    congrArg (fun s => core.proj R.p _ s) (x.property.trans eq.symm)
  have v : (flags Z).app x = u.u.nudge u.n 0 t w.val.1.src.2 :=
    Adapt.adapt_gust ..
  change (Dock.mark b (dst Z)).val x ^ m ∣ core.proj R.p _
    ((flags Z).app x i - b.backdrop.tag.app x.val.2 i)
  erw [a,v,h,← eq]
  simpa only [map_pow] using! map_dvd (core.proj R.p A).hom
    (bound (T := u.u) d t w.val.1.src.2 (e.app x.val.2) i)

variable [LandAPI S] [IsPerfect R.p R.line] [ChartDimAPI R.k] [AmpleAPI] {Z}

theorem launch (api : HasSchemeRed R.k) (aff : IsAffine S.inputs)
    (hb : b.Admissible) (z : Z.Good) :
    ∃ m, ∀ T N, Crewed.Deep N m → (∃ e, Matches b.backdrop T N e) → Steps T N Z.lift := by
  have hx (T') (N') : Charted (sway T' N' Z.lift 0) :=
    (sway_space _ _ (Y := Z.lift) 0 z.charted).1
  obtain ⟨m,hm⟩ := (Dock.lift api hb (hx ..) z
    (cut Z z.projective.polarized.choose_spec.separated aff)).exists
  use m+1
  rintro T N d ⟨e,h⟩
  obtain ⟨u,rfl,rfl⟩ := tag T N
  obtain ⟨g,hg⟩ := hm (hx ..) _ (near Z u d h)
  exact ⟨0,g,hg.trans (Adapt.adapt_rocked ..)⟩

end Sail
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
