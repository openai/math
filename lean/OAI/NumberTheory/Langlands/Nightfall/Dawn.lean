module

public import OAI.NumberTheory.Langlands.Nightfall.CoverNat
public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.NumberTheory.Langlands.Length.Flat.Reflect
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# The dawn construction

Common setting: a functor F from bundles (some tensor category)
to formal bundles. Write red for its reduction at width d. We assume:

* sufficient presentation property of red,
* a second product on torsion (star) having red as semitensor functor too,
  compatible along up,
* a star prefix map making the constraint unital.

The comparison extends from reductions, respecting both structures
and subdivision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Nightfall

open CategoryTheory.Langlands
open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]
variable {B : Ac} [Tensor B]

@[instance_reducible] def red (F : TFun B (FB C)) (d : ℝ) : STFun B C where
  toAF := F.toAF.seq (win d)
  mul A B := (win d).iso (F.mul A B)
  mul_nat f g := by
    simpa only [AF.map_seq] using!
      congrArg (win d).map (F.mul_nat f g)
  assoc A B D := by
    have h := congrArg (win d).map (F.assoc A B D)
    simpa only [AF.map_seq, FB.win_tensor_map, AF.map_aid] using! h
  braid A B := by simpa only [AF.map_seq] using! congrArg (win d).map (F.braid A B)

variable (F : TFun B (FB C))

@[instance_reducible] def one (d : ℝ) :
    IsoA (win d (winUnit C)) (red F d (tUnit B)) :=
  (win d).iso F.unit

theorem red_down {d e : ℝ} (h : d ≤ e) (A A' : B) :
    ((red F e).mul A A').hom ≫ₐ down (F (A ⊗ₒ A')) h =
      down (F A) h ⊗ₐ down (F A') h ≫ₐ ((red F d).mul A A').hom :=
  (down_nat (F.mul _ _).hom h).symm


theorem red_unit (d : ℝ) (A : B) :
    winTail d (red F d A) ≫ₐ red F d A ◁ₐ (one F d).hom ≫ₐ
      ((red F d).mul A (tUnit B)).hom ≫ₐ (red F d).map (tRUnit A).hom =
    aid _ := by
  have h := congrArg (fun x => (win d).map ((tRUnit (F A)).inv ≫ₐ x)) (F.runit A)
  simpa only [IsoA.inv_hom, AF.map_seq,FB.win_tensor_map,AF.map_aid] using! h

variable [StarTensor C]

/-- Second product as prefix product. -/
structure Prefix (C : Ac) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] where
  leftExact (X : C) : (sLeft X).LeftExact
  tau_star (t : ℝ) (X Y : C) : tau t (X ⋆ₒ Y) = X ◁ₛ tau t Y
  profile_star (e : Eval C) (X Y : C) (t : ℝ) :
    (evlen e).profile (X ⋆ₒ Y) t = (evlen e).profile X t * (evlen e).profile Y t
  pref (d : ℝ) (X : C) : Mor (X ⋆ₒ win d (winUnit C)) X
  pref_mono (d : ℝ) (X : C) : (pref d X).Monic
  pref_exact (d : ℝ) (X : C) : ExactA (pref d X) (tau d X)
  pref_nat (d : ℝ) {X Y : C} (f : Mor X Y) :
    pref d X ≫ₐ f = f ▷ₛ win d (winUnit C) ≫ₐ pref d Y
  pref_triangle (d : ℝ) (X Y : C) :
    pref d X ▷ₛ Y =
    (sAssoc X (win d (winUnit C)) Y).hom ≫ₐ
      X ◁ₛ ((sBraid _ Y).hom ≫ₐ pref d Y)
  up_pref {d d' : ℝ} (h : d ≤ d') (X : C) :
    X ◁ₛ up (winUnit C) h ≫ₐ pref d' X = pref d X

structure Horizon (F : TFun B (FB C)) extends Prefix C where
  night (d : ℝ) : Night (red F d).toAF
  unit (d : ℝ) (A : B) :
    ((night d).δ A (tUnit B)).hom ≫ₐ red F d A ◁ₛ (one F d).inv ≫ₐ pref d _ =
      (red F d).map (tRUnit A).hom
  lift {d e : ℝ} (h : d ≤ e) (A A' : B) :
    up (F (A ⊗ₒ A')) h ≫ₐ ((night e).δ A A').hom =
      ((night d).δ A A').hom ≫ₐ up (F A) h ⋆ₐ up (F A') h
  canopy (d : ℝ) : Canopy (Killed d) (red F d).toAF
  embed (d : ℝ) (X : C) (hx : Killed d X) : ∃ A, ∃ i : Mor X (red F d A), i.Monic

namespace Horizon

variable {F : TFun B (FB C)} (k : Horizon F)

@[instance_reducible] def dawn (d : ℝ) : Dawn (Killed d) (red F d) where
  toNight := k.night d
  left := TailTensor.rightExact
  right := tRight_rightExact
  canopy := k.canopy d

abbrev cmp (d : ℝ) := (k.dawn d).comp

variable {d e : ℝ} {X Y Z : C}

theorem cmp_unit (hx : Killed d X) :
    winTail d X ≫ₐ k.cmp d X (win d (winUnit C)) ≫ₐ k.pref d X = aid X := by
  obtain ⟨A,p,hp⟩ := (k.canopy d).cover hx
  have s := (k.dawn d).square hx (killed_win _ _) p (one F d).inv
  have h : p ▷ₐ win d (winUnit C) =
      red F d A ◁ₐ (one F d).hom ≫ₐ p ⊗ₐ (one F d).inv := by rw [← tMap_seq]; simp
  apply hp.cancel.mp
  rw [← Mor.seq_assoc,winTail_nat,h,Mor.seq_assoc,Mor.seq_assoc, ← Mor.seq_assoc _ (k.cmp ..)]
  rw [s,Dawn.pair, ← swl_seq_swr]
  simp only [Mor.seq_assoc]
  rw [← k.pref_nat]
  rw [← Mor.seq_assoc _ (k.pref ..),
    ← Mor.seq_assoc _ (_ ≫ₐ k.pref _ _)]
  rw [show (k.dawn d).toNight = k.night d from rfl,k.unit,Mor.seq_aid]
  simpa only [Mor.seq_assoc,Mor.aid_seq] using congrArg (· ≫ₐ p) (red_unit F d A)


include k in
theorem right_monic {i : Mor X Y} (hi : i.Monic) (Z : C) : (i ▷ₛ Z).Monic := by
  have h : ((sBraid X Z).hom ≫ₐ Z ◁ₛ i).Monic :=
    (sBraid _ _).hom_monic.seq ((k.leftExact _).map_monic hi)
  rw [← sBraid_nat] at h
  exact fun _ _ e => h (by simp only [Mor.seq_apply,e])

include k in
theorem tau_right (t : ℝ) (X Y : C) : tau t (X ⋆ₒ Y) = tau t X ▷ₛ Y := by
  apply (sBraid X Y).hom_monic.cancel.mp
  rw [tau_nat,k.tau_star,sBraid_nat]

theorem lift_pair (h : d ≤ e) (A A' : B) :
    (k.dawn e).pair A A' ≫ₐ down (F A) h ▷ₛ red F e A' =
      down (F A) h ⊗ₐ down (F A') h ≫ₐ
      (k.dawn d).pair A A' ≫ₐ red F d A ◁ₛ up (F A') h := by
  apply (k.right_monic (monic_up _ h) _).cancel.mp
  simp only [Dawn.pair,Mor.seq_assoc]
  erw [← swr_seq,down_up,swl_seq_swr]
  erw [← k.tau_right, ← tau_nat _ ((k.dawn e).δ A A').hom]
  erw [show (k.dawn d).toNight = k.night d from rfl, ← k.lift]
  erw [← Mor.seq_assoc (_ ⊗ₐ _), ← red_down, Mor.seq_assoc,
    ← Mor.seq_assoc (down _ _), down_up]
  rfl


theorem subdivide {Y' : C} (h : d ≤ e) (hx : Killed d X) (hy : Killed e Y)
    (hy' : Killed d Y') {p : Mor Y Y'} {i : Mor Y' Y}
    (hpi : p ≫ₐ i = tau (e - d) Y) :
    X ◁ₐ p ≫ₐ k.cmp d X Y' ≫ₐ X ◁ₛ i = k.cmp e X Y := by
  obtain ⟨A,a,ha⟩ := (k.canopy d).cover hx
  obtain ⟨B,b,hb⟩ := (k.canopy e).cover hy
  let f : Mor (red F e A) (red F d A) := down (F A) h
  let g : Mor (red F e B) (red F d B) := down (F B) h
  let u : Mor (red F d B) (red F e B) := up (F B) h
  have hf : f.Epic := epic_down _ _
  have hg : TailProj d g := tailProj_down ..
  obtain ⟨c,hc⟩ : ∃ c, g ≫ₐ c = b ≫ₐ p := by
    exact ⟨_, hg.exact.seq_desc hg.epic _ (by rw [tau_nat,killed_iff_tau.mp hy',Mor.seq_zero])⟩
  have j : c ≫ₐ i = u ≫ₐ b := by
    apply hg.epic.cancel.mp
    rw [← Mor.seq_assoc,hc,Mor.seq_assoc,hpi,← tau_nat,
      ← Mor.seq_assoc, show g ≫ₐ u = _ from down_up _ _]
    rfl
  apply ((k.dawn e).tensor_epi (hf.seq ha) hb).cancel.mp
  unfold cmp
  rw [(k.dawn e).square (hx.mono h) hy, ← Mor.seq_assoc, ← tMap_seq,
    Mor.seq_aid,← hc, tMap_seq, Mor.seq_assoc,
    ← Mor.seq_assoc _ ((k.dawn d).comp ..), (k.dawn d).square hx hy',
    Mor.seq_assoc, ← sMap_seq, Mor.seq_aid, j]
  rw [show a ⋆ₐ (u ≫ₐ b) = _ from
      (show _ = red F d A ◁ₛ u ≫ₐ a ⋆ₐ b by rw [← sMap_seq,Mor.aid_seq]),
      ← Mor.seq_assoc ((k.dawn d).pair ..), ← Mor.seq_assoc]
  have j' : (k.dawn e).pair A B ≫ₐ f ▷ₛ red F e B =
      f ⊗ₐ g ≫ₐ (k.dawn d).pair A B ≫ₐ red F d A ◁ₛ u := k.lift_pair h A B
  rw [← j',Mor.seq_assoc,← sMap_seq,Mor.aid_seq]

omit [StarTensor C] in
theorem red_killed (F : TFun B (FB C)) (d : ℝ) (A : B) : Killed d (red F d A) :=
  killed_win ..

theorem cmp_monic (A : B) (hx : Killed d X) : (k.cmp d (red F d A) X).Monic := by
  obtain ⟨B,i,hi⟩ := k.embed _ _ hx
  have h := red_killed F d A
  have b := red_killed F d B
  have hc : ((k.dawn d).comp (red F d A) (red F d B)).Monic := by
    have e := (k.dawn d).square h b (aid _) (aid _)
    rw [tMap_aid,Mor.aid_seq,sMap_aid,Mor.seq_aid] at e
    rw [e]
    exact (IsoA.hom_monic _).seq (IsoA.hom_monic _)
  have hi' : (red F d A ◁ₐ i).Monic := monic_win_tensor (F A) b hi
  have w := hi'.seq hc
  rw [← (k.dawn d).comp_nat h hx h b] at w
  exact fun _ _ e => w (by simp only [Mor.seq_apply]; exact congrArg (red F d A ◁ₛ i) e)

theorem image (e : Eval C) (hd : 0 ≤ d) (hx : Killed d X) (hy : Killed d Y) :
    (evlen e).rk (k.cmp d X Y) =
      ∫ t in (0:ℝ)..d, (evlen e).profile X (d-t) * (evlen e).profile Y t := by
  obtain ⟨A,i,hi⟩ := k.embed _ _ hx
  have h := red_killed F d A
  unfold cmp
  rw [← Length.rk_seq_monic _ _ (k.right_monic hi Y), (k.dawn d).comp_nat hx hy h hy,
    Length.rk_seq_monic _ _ (k.cmp_monic A hy)]
  have s : ShortExactA i i.range.proj := ⟨hi, i.exact_range, Sb.proj_epic _⟩
  obtain ⟨l,r⟩ := tRight_rightExact Y s.exact s.epic
  exact Length.Flat.rank_tensor hd (Length.flat_win _ (F A) d) s l r
    (h.tensor_right Y) Y (profile_tensor _ _ _) (profile_tensor _ _ _)

include k in
theorem killed_star (hx : Killed d X) (Y : C) : Killed d (Y ⋆ₒ X) := by
  rw [killed_iff_tau,k.tau_star,killed_iff_tau.mp hx]
  exact (sLeft Y).map_zero _ _

@[instance_reducible] def windowTensor : WindowTensor C where
  leftExact := k.leftExact
  tau_star := k.tau_star
  profile_star := k.profile_star
  winPref := k.pref
  winPref_mono := k.pref_mono
  winPref_exact := k.pref_exact
  winPref_nat := k.pref_nat
  winPref_triangle := k.pref_triangle
  up_winPref := k.up_pref
  winComp := k.cmp
  winComp_nat := (k.dawn _).comp_nat
  winComp_braid := (k.dawn _).comp_braid
  winComp_assoc hx hy hz := (k.dawn _).comp_assoc hx hy hz (k.killed_star hy _) (k.killed_star hz _)
  winComp_unit := k.cmp_unit
  winComp_subdivide h hx hy hy' _ _ _ _ := k.subdivide h hx hy hy'
  winComp_image e _ _ _ hd hx hy := k.image e hd hx hy

end Horizon
end OAI.NumberTheory.Langlands.Nightfall
