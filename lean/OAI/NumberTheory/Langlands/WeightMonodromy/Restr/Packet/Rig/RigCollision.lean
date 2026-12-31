module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig.RigBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PatchLaws
public import OAI.NumberTheory.Langlands.AR.Room.Shade
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack.StackCore

/-!
# Comparing rectangles in a rig

Transport the patch laws from the origin in the hub. Comparisons
inside the hub descend despite loss of injectivity on emission.
For overlap bounds measured inside a jet we don't need to project.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig

open scoped Ac
open Filter Thick
open Request

variable {K P : GField} {r : Request K P}

open Real (exp)

section

variable {D : ℝ} {R : AR (weights P)} {S : R.Stationary} (B : Rig r D S)
variable (v : r.V) (s : ℝ)

abbrev hall := B.room (r.spur D v s) v

abbrev skin : Skin K.G (B.hall v s) :=
  chamberSkin (B.hall v s) (B.disk v s).mark (B.disk v s).bend

lemma cap_zero : (B.skin v s).cap 0 = 0 := shift_zero _

lemma area_eq (z : B.hall v s) : (B.skin v s).area z = rk z := by
  rw [Skin.area, cap_zero, (B.hall v s).rk_zero, sub_zero]

lemma skin_bot (x T) : 0 ≤ (B.skin v s).rect x T := by
  change 0 ≤ (B.hall v s).prism.strip _ _ _
  rw [AR.Room.prism_strip]
  exact (shift_zero _).symm.trans_le ((B.hall v s).shift_le_lift _)

lemma skin_zero {T} (h : T ≤ 0) (x) : (B.skin v s).rect x T = 0 := by
  change (B.hall v s).prism.strip _ _ _ = _
  rw [AR.Room.prism_strip, (B.hall v s).lift_of_ge h, shift_zero]

abbrev look {w J l t} (A : Sb ((B.placeDiag v).jet s w J l t)) : B.hall v s :=
  (B.hall v s).see (U := B.target v s w J) A

end

namespace Wave

variable {I : Type} {F : Filter I}
    {D : I → ℝ} {R : I → AR (weights P)} {S : ∀ i, (R i).Stationary}
    {B : ∀ i, Rig r (D i) (S i)} (h : Wave F B)
variable (patch : PatchThm.{0}) (v : r.V)

local notation "Ph" => r.phase v.val
local notation "placeFamily" => fun i => placeDiag (B i) v

variable {s w u l t : ℝ} {J H : Band K.G} {X Y Z : Stack K.G}

include h

lemma seen (s) (hu : w ≤ u) (hj : J ≤ H) (l t) :
    ∀ᶠ i in F,
      (B i).look v s ((((B i).placeDiag v).send s w J s u H).seg l t).range =
        ((B i).hall v s).prism.strip l t ((B i).target v s w J) := by
  filter_upwards [h.send_range v s hu hj l t] with i e
  rw [AR.Room.prism_strip]
  exact congrArg ((B i).hall v s).lift e

lemma group (s w) (hy : X.Sub Y) (l t) :
    ∀ᶠ i in F, (B i).look v s (((B i).placeDiag v).group s w X l t Y) =
      ((B i).hall v s).prism.strip l t ((B i).target v s w Y.band) :=
  h.seen v s le_rfl hy.band_le l t

include patch

lemma laws (s) {b} (hb : 0 ≤ b) :
    ∀ᶠ i in F, ((B i).skin v s).Laws r.world v Ph b := by
  let d := h.sweep v s
  filter_upwards [d.hub, d.root.eventually (eventually_ge_atTop (b * logPrime r.anchor)),
    d.width.eventually (eventually_ge_atTop (b * ((Ph).L / (Ph).e)))] with i g j k
  exact patch r v _ (((B i).disk v s).chamber g hb j k)

omit patch h in
private lemma compare
    (p : ∀ᶠ i in F,
      ((B i).skin v s).rect (J.profile w) (t-l) ≤
      ((B i).skin v s).rect (H.profile u) (t-l)) :
    PlaceDiagram.EarlyForward F (placeFamily) r.world v s w J u H l t := by
  have q : ∀ᶠ i in F,
      (R i).sp v.val ((B i).target v s w J) l t ≤
      (R i).sp v.val ((B i).target v s u H) l t :=
    p.mono fun i e => ((B i).hall v s).shade_compare e
  exact ⟨fun i => (R i).hook _ _ _ _ _,
    q.mono fun i e => (R i).hook_monic _ e,
    fun _ _ _ => q.mono fun i e => (R i).hook_flash _ e _⟩

lemma forward (ord : v ∈ r.world.ordinary) (s) (hw : 0 ≤ w) (hu : w ≤ u)
    (hJ : r.world.Short J) (hH : r.world.Short H) (hp : r.world.Pair v J H)
    (dep : t-l ≤ (u-w) * (exp H.left * r.world.L v)) :
    PlaceDiagram.EarlyForward F (placeFamily) r.world v s w J u H l t := by
  apply compare
  filter_upwards [h.laws patch v s (hw.trans hu)] with i g
  rcases le_total 0 (t-l) with ht|ht
  · exact g.forward ord hw hu le_rfl hJ hH hp ht dep
  · rw [skin_zero _ _ _ ht]
    exact skin_bot ..

lemma coincide (s) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (hX : X.Valid Ph r.world.span) (hY : Y.Valid Ph r.world.span)
    {j} (shift : X.Shift Ph j Y) (hle : X.total w ≤ Y.total u)
    (hlt : l ≤ t)
    (dep : t-l ≤ (Y.total u - X.total w) * ((Ph).L / (Ph).e) * exp (min X.l Y.l)) :
    PlaceDiagram.EarlyForward F (placeFamily) r.world v s w X.band u Y.band l t := by
  apply compare
  filter_upwards [h.laws patch v s (Y.total_nonneg hu)] with i g
  exact g.coincide hw hu hX hY shift hle le_rfl (sub_nonneg.mpr hlt) dep

lemma reverse (ord : v ∈ r.world.ordinary) (s x)
    {u'} (hu' : 0 ≤ u') (hu : u' ≤ u) (hw : u - u' ≤ w)
    (hJ : r.world.Short J) (hH : r.world.Short H) (hp : r.world.Pair v J H)
    {d} (ht : d ≤ t)
    (dep : d-l ≤ (w-(u-u')) * (exp H.left * r.world.L v))
    (wide : (w+u') * (exp H.right * r.world.L v) ≤ t-l) :
    ∀ᶠ i in F,
      let p := (B i).placeDiag v
      ((p.emit s u H x).seg l d ≫ₐ (p.slab x).ch l d l t).range ≤
        ((p.emit s w J x).seg l t).range ⊔ ((p.emit s u' H x).seg l t).range := by
  have hz : 0 ≤ w + u' := add_nonneg ((sub_nonneg.mpr hu).trans hw) hu'
  filter_upwards [h.laws patch v s hz] with i g
  let c := (B i).skin v s
  have e : c.rect (H.profile u) (d-l) ≤ c.rect (J.profile w) (t-l) ⊔
      c.rect (H.profile u') (t-l) := by
    rcases le_total 0 (d-l) with hd|hd
    · exact g.reverse ord hu' hu hw le_rfl hJ hH hp hd (sub_le_sub ht le_rfl) dep wide
    · exact ((skin_zero _ _ _ hd _).le.trans (skin_bot ..)).trans le_sup_left
  exact ((B i).hall v s).shade_reverse e ht _

lemma defect (s) (hw : 0 ≤ w) (hX : X.Valid Ph r.world.span)
    {c} (hs : X.Split Ph c Y Z) (hlt : l ≤ t) :
    ∀ᶠ i in F, rk (((B i).placeDiag v).group s w X l t Y ⊓
      ((B i).placeDiag v).group s w X l t Z) ≤
        K.d * mass w Y.band * Z.total w * c * exp X.r := by
  filter_upwards [h.laws patch v s (X.total_nonneg hw),
    h.group v s w hs.left l t, h.group v s w hs.right l t] with i g a b
  have e := g.defect hw hX le_rfl hs (sub_nonneg.mpr hlt)
  rw [area_eq, K.card_G] at e
  exact (((B i).hall v s).shade_overlap a b).le.trans e

end Wave
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
