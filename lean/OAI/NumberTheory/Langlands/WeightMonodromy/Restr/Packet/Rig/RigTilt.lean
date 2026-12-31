module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig.RigCollision
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack.StackCore

/-!
# Moving critical tilt

Use `Shade`: the origin patch laws give splitting, overlap control
etc. at the starting depth of a window. To sweep the tilt through
the window translate it, then intersect with the rectangle on the
full window; modulo the initial segment this loses no information.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig

open scoped Ac
open Filter Thick
open Request

variable {K P : GField} {r : Request K P}

section

variable {D : ℝ} {R : AR (weights P)} {S : R.Stationary} (B : Rig r D S)
variable (v : r.V) (s w : ℝ) (X : Stack K.G) (l t d : ℝ)

abbrev peak := (B.skin v s).critical (r.phase v.val) w X

/-- Tilt at date d in window [l,t]. -/
abbrev z : Sb ((B.placeDiag v).jet s w X.band l t) :=
  (B.hall v s).shade (B.target v s w X.band) l t (B.peak v s w X) d

abbrev daytime :=
  (B.hall v s).Day (B.target v s w X.band) l t (B.peak v s w X) d
    (X.alt (r.phase v.val) w X.r)

end

namespace Wave

variable {I : Type} {F : Filter I}
    {D : I → ℝ} {R : I → AR (weights P)} {S : ∀ i, (R i).Stationary}
    {B : ∀ i, Rig r (D i) (S i)} (h : Wave F B)
variable (patch : PatchThm.{0}) (v : r.V)

local notation "Ph" => r.phase v.val
local notation "placeFamily" => fun i => placeDiag (B i) v

variable {s w u l t : ℝ} {J H : Band K.G} {X Y Z : Stack K.G}
variable {d : ℝ}

private lemma rate (hw : 0 ≤ w) :
    0 ≤ X.total w * ((Ph).L / (Ph).e) :=
  mul_nonneg (X.total_nonneg hw)
    (div_nonneg (r.place v).phaseData_valid.L_pos.le (Nat.cast_nonneg _))

private lemma heights (hw : 0 ≤ w) (hX : X.Valid Ph r.world.span) :
    0 ≤ X.alt Ph w X.l ∧ X.alt Ph w X.l ≤ X.alt Ph w X.r :=
  ⟨mul_nonneg (rate v hw) (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hX.lt.le) (rate v hw)⟩

include h patch

private lemma day (s) (hw : 0 ≤ w) (hX : X.Valid Ph r.world.span)
    (hd : l ≤ d) (ht : d + X.alt Ph w X.r ≤ t) :
    ∀ᶠ i in F, (B i).daytime v s w X l t d := by
  filter_upwards [h.laws patch v s (X.total_nonneg hw)] with i g
  have a := heights v hw hX
  have e := g.sits_inside hw hX le_rfl le_rfl
  exact ⟨a.1.trans a.2, hd, ht, (skin_bot ..).trans e.1, e.2⟩

private lemma sandwich (s) (hw : 0 ≤ w) (hX : X.Valid Ph r.world.span)
    (hd : l ≤ d) (ht : d + X.alt Ph w X.r ≤ t) {p} (hp : p ∈ Set.Icc 0 1) :
    ∀ᶠ i in F,
      let age := ((((B i).placeDiag v).send s (p*w) X.band s w X.band).seg l t).range
      let cut a := ((((B i).placeDiag v).jet s w X.band).ch l (d + (1-p) * a) l t).range
      let z := (B i).z v s w X l t d
      age ⊓ cut (X.alt Ph w X.l) ≤ z ∧ z ≤ age ⊔ cut (X.alt Ph w X.r) := by
  have pw := mul_le_of_le_one_left hw hp.2
  filter_upwards [h.day patch v s hw hX hd ht, h.laws patch v s (X.total_nonneg hw),
    h.seen v s pw (le_refl X.band) l t] with i k g a
  have high := g.sandwich hw hX le_rfl k.fits hp
  have c := heights v hw hX
  have c0 := sub_nonneg.mpr hp.2
  have c1 := mul_nonneg c0 c.1
  have c2 := mul_le_mul_of_nonneg_left c.2 c0
  have c3 := (mul_le_of_le_one_left (c.1.trans c.2) (sub_le_self 1 hp.1)).trans k.fits
  refine ⟨k.lower a c1 (c2.trans c3) ?_, k.upper a (c1.trans c2) c3 high.2⟩
  rw [AR.Room.shade_inf_scalar _ c1 (c2.trans c3)]
  exact high.1

lemma tiltLaw (s) (hw : 0 ≤ w) (hX : X.Valid Ph r.world.span) (l t) :
    PlaceDiagram.EarlyTiltLaw F (placeFamily) Ph K.d s w X l t
      (fun d i => (B i).z v s w X l t d) where
  mono _ he _ := Eventually.of_forall fun i => ((B i).hall v s).shade_mono _ _ _ _ he
  len_group {d d'} hd he ht {Y} hy := by
    filter_upwards [h.day patch v s hw hX (hd.trans he) ht, h.group v s w hy l t,
      h.rk_target v s w Y.band] with i k a n
    exact (k.increment a hd he).trans (by rw [n, max_eq_left hw]; ring)
  split {d} hd ht {Y Z} hs := by
    filter_upwards [h.day patch v s hw hX hd ht, h.laws patch v s (X.total_nonneg hw),
      h.group v s w hs.left l t, h.group v s w hs.right l t] with i k g a b
    exact k.split a b (g.split hw hX le_rfl hs k.fits)
  sandwich {_} hd ht {_} hp := h.sandwich patch v s hw hX hd ht hp

lemma tilt (s l t) :
    PlaceDiagram.EarlyHasTilt F (placeFamily) r.world v Ph K.d s l t := by
  refine ⟨fun w X d i => (B i).z v s w X l t d,
    fun _ _ hw hX => h.tiltLaw patch v s hw hX l t, ?_⟩
  intro w u X Y hw hu hX hY sh e x _ _ d hd ht
  have alt : Y.alt Ph u Y.r = X.alt Ph w X.r := by
    have r' : Y.r = X.r := by simpa using sh.r
    rw [Stack.alt, Stack.alt, r', e]
  have ht' : d + Y.alt Ph u Y.r ≤ t := by rwa [alt]
  filter_upwards [h.day patch v s hw hX hd ht, h.day patch v s hu hY hd ht',
    h.laws patch v s (X.total_nonneg hw)] with i k k' g
  let f := (B i).proj (r.spur (D i) v s) (r.node (D i) x)
  have eq : (B i).peak v s w X = (B i).peak v s u Y :=
    g.shift_equal hw hu hX hY sh e le_rfl
  refine (k.flash f).trans (Eq.trans ?_ (k'.flash f).symm)
  rw [eq]

end Wave
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
