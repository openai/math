module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Compatibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.NestedLabels
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Relative

/-!
# Identifying the FlagTemplateLaws

In a furnace paired with a cold model, FlagTemplateLaws membership is
equivalent to full metric or to the single positive sheet test
(at all warm widths).

Cf. Conjecture.Template.Width.Shape, .TensorBound (hale adapts hail);
using Shine (building on Compass).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice Circuit
open Screen CAT Deck
open scoped unitInterval

variable {ι : Type} {m : ValuedScale ι} {n : ℕ}

namespace Screen

variable [OperatorBounds] {s : Screen m} {X Y : Safe m}

lemma Floor.view {d : Deck X Y n} {p x} (f : s.Floor) (hx : X.Warm) (e : d.Played p x) :
    s.view x = s.clock d p.lim :=
  f.agree hx e _ (Or.inr rfl)

lemma Shiny.metric {d : Deck X Y n} {p x q y} (f : s.Shiny) (hx : X.Warm)
    (e : d.Played p x) (k : d.Played q y) :
    dist (s.view x) (s.view y) ^ 2 = energy X.rate (p.lim-q.lim) := by
  rw [f.view hx e, f.view hx k]
  exact f.iso hx d ..

lemma Shiny.apartmentIsometries (f : s.Shiny) : ApartmentIsometries s where
  point {_ _ _} hx {_ _} x := ⟨(f.tentGeometryLaws.gem_pick hx x).sharp,(f.tentGeometryLaws.gem_pick hx x).balanced⟩
  metric {_ _ _} hx {_ _ _} x y := f.metric hx ⟨x,rfl⟩ ⟨y,rfl⟩
  interpolate {_ _ _} hx {_ _ _ _} x y z t e := by
    apply Zone.point_injective
    rw [Zone.point_chord,(f.tentGeometryLaws.gem_pick hx x).sharp.point,(f.tentGeometryLaws.gem_pick hx y).sharp.point,
      (f.tentGeometryLaws.gem_pick hx z).sharp.point,f.view hx ⟨x,rfl⟩,f.view hx ⟨y,rfl⟩,
      f.view hx ⟨z,rfl⟩,e]
    exact (f.icy.straight hx _ _ _ _).symm

end Screen

variable {C : PriceSystem ι} {X Y : Safe C.mood}

lemma point_live [OperatorBounds] (x : Hall C X) {y : Track X} (h : x.val = y.lat C) :
    x.point = (live C).view y :=
  let s : (live C).Sharp y := sharp_of_cell x h
  Component.ext (h.trans s.frame.val.symm)

namespace FlagTemplateLaws
variable [OperatorBounds] (g : FlagTemplateLaws C)
include g

lemma spot (hx : X.Warm) : (live C).Spot X := by
  intro a u t b k h
  rw [← point_live _ (g.val_ghz hx k), ← point_live _ (g.val_ghz hx h)]
  exact g.dist_ghz_sq hx k h

open MeasureTheory ProbabilityTheory in
lemma gaussian (hx : X.Warm) (a b : ℝ) :
    CentroidCosts.relative (C.ghz X a a) (C.ghz X b b) = gaussianReal 0 (X.rate * (a-b)^2).toNNReal := by
  apply Eq.symm
  apply CentroidCosts.eq_relative ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  funext s
  rw [g.call_wire hx, ← normalCall_eq hx.nonneg, sub_sq_comm]
  rfl

end FlagTemplateLaws

namespace PairingV

variable [ColdSwitchLaws] [Slate] {b : ColdModel C.mood} {v : ι → Tensor.Flat.Profile}
  (h : PairingV C b v)
include h

lemma shiny (g : FlagTemplateLaws C) : (live C).Shiny :=
  h.light.shiny (fun _ => g.spot)

lemma calls (f : (live C).Shiny) (hx : X.Warm)
    {d : Deck X Y n} {p x q y} (a : d.Played p x) (k : d.Played q y) :
    call ((live C).view x) ((live C).view y) = call (b.screen.view x) (b.screen.view y) := by
  have w : dist ((live C).view x) ((live C).view y) = dist (b.screen.view x) (b.screen.view y) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      ((f.metric hx a k).trans (h.toRealizesProfiles.shiny.metric hx a k).symm)
  exact ((h.dist_iff (h.toRealizesProfiles.frost hx a) (h.toRealizesProfiles.frost hx k)).mp w).1

lemma passage : Passage C b where
  frame {_ _ _} hx {_ _} x := h.light.frame hx ⟨x,rfl⟩
  cheap {_ _ _} hx {_ _ _} x y := by
    rw [h.light.view hx ⟨x,rfl⟩,h.light.view hx ⟨y,rfl⟩]
    exact h.light.cheap hx _ trivial trivial
  exact g := (h.shiny g).apartmentIsometries
  calls g {_ _ _} hx {_ _ _} x y := h.calls (h.shiny g) hx ⟨x,rfl⟩ ⟨y,rfl⟩

end PairingV

theorem FlagApartmentLaws.of_prerequisites [ColdSwitchLaws] [Slate] : FlagApartmentLaws where
  kiln := inferInstance
  cold h := h.V.shiny.apartmentIsometries
  paired h := h.V.passage
  gaussian g := g.gaussian

/-! ### Back to the FlagTemplateLaws -/

namespace PairingV

variable [ColdSwitchLaws] [Slate] {b : ColdModel C.mood} {v : ι → Tensor.Flat.Profile}
  (h : PairingV C b v)
variable (f : (live C).Shiny) (hx : X.Warm) (hy : Y.Warm) (g : Color X)

include f hx

omit [Slate] in
private lemma point_flag (a u : ℝ) :
    (C.flag X g a u).point = (live C).view (solo X g (a,u)) := by
  rw [PriceSystem.flag,ite_eq_left hx]
  exact (f.tentGeometryLaws.gem_solo hx g (a,u)).sharp.point

omit [Slate] in
private lemma val_flag (a u : Drop C.mood) :
    (C.flag X g a.lim u.lim).val = (pennant X g a u).lat C := by
  rw [Zone.val,point_flag f hx]
  change (((live C).camp X g).single (a.lim,u.lim)).val = _
  rw [← f.view_pennant hx g a u]
  exact (f.tentGeometryLaws.gem_pennant hx ..).frame.val

omit [Slate] in
private lemma val_solo (a u : ℝ) :
    (C.flag X g a u).val = (solo X g (a,u)).lat C :=
  val_flag f hx g (.fixed a) (.fixed u)

omit [Slate] in
private lemma val_curtain {a u} (k : a ≤ u) :
    (C.ghz X a u).val = (Track.curtainAt X a u).lat C := by
  rw [← C.flag_of_le X (hue X) k,val_solo f hx,solo_curtain _ k]

omit [Slate] in
private lemma val_wire (a : Drop C.mood) :
    (C.ghz X a.lim a.lim).val = (a.wire X).lat C := by
  rw [← C.flag_diag X (hue X),val_flag f hx]
  exact pennant_diag (s := .live C) ..

include h

omit hx in
lemma fountain : Fountain C where
  prod := h.laced.pack
  relabel {_ _ _ _} e := h.laced.relabel e
  allShared {_} hX {_ _} p := (val_curtain f hX p.le).trans (h.laced.taps _ _ _ _ _).symm

private lemma run_ghz (e : ∀ i, X i ≃ Y i) (a u : ℝ) :
    run (AdmissibleGate.perm e) (C.ghz X a u) = C.ghz Y a u := by
  rw [← C.ghz_max X,← C.ghz_max Y]
  exact Zone.ext ((h.laced.relabel e (val_curtain f hx (le_max_left ..))).trans
    ((Track.lat_curtain_relabel ..).trans
      (val_curtain f (hx.equiv e) (le_max_left ..)).symm))

omit [Slate] in
private lemma vol_flag (a u : ℝ) : vol (C.flag X g a u) = 0 := by
  rw [← Zone.vol_point,point_flag f hx]
  exact (f.frame_solo hx ..).vol_view (h.toRealizesProfiles.frost hx (plays_solo ..)).lit

include hy in
private lemma pack_flag (k : Color Y) (a u : ℝ) :
    C.flag X g a u ⊠ C.flag Y k a u = C.flag (X ◇ Y) (fun i => prodAdd (g i) (k i)) a u :=
  Zone.ext ((h.laced.pack (val_solo f hx ..) (val_solo f hy ..)).trans
    ((Track.lat_signed_prod ..).trans (val_solo f (hx.pair hy) ..).symm))

omit [Slate] in
private lemma wing_flag (F : ∀ i, Table (g i)) (a u : ℝ) :
    run (wing X h.armed hx F) (C.flag X (fun i => (F i).freq) a u) = C.flag X g u a :=
  Zone.ext (by
    rw [Hall.val_run,val_solo f hx,val_solo f hx]
    exact Track.lat_turn ..)

omit [Slate] h in
private lemma dist_flag_sq (a u c d : ℝ) :
    dist (C.flag X g a u) (C.flag X g c d) ^ 2 =
      X.rate / 2 * ((a-c)^2 + (u-d)^2) := by
  change dist (C.flag X g a u).point (C.flag X g c d).point ^ 2 = _
  rw [point_flag f hx,point_flag f hx,mul_add]
  exact f.single_iso hx g (a,u) (c,d)

private lemma call_flag (a u c d s : ℝ) :
    call (C.flag X g a u) (C.flag X g c d) s =
      call (b.screen.view (solo X g (a,u))) (b.screen.view (solo X g (c,d))) s := by
  rw [← Zone.call_point,point_flag f hx,point_flag f hx]
  exact congrFun (h.calls f hx (plays_solo X g (a,u)) (plays_solo X g (c,d))) s

open OAI.Analysis

private lemma call_wire (a u s : ℝ) :
    call (C.ghz X a a) (C.ghz X u u) s = ExteriorCost.gaussianCall ((u - a) * Real.sqrt X.rate) s := by
  rw [← C.flag_diag X (hue X), ← C.flag_diag X (hue X) u,h.call_flag f hx]
  apply (HeightGroup.strictMono_liftH (H := OAI.Analysis.RealGerm b.U)).injective
  have fr := h.toRealizesProfiles.shiny.frame_solo hx (hue X)
  erw [(fr _).call (fr _), solo_diag, solo_diag]
  exact h.toRealizesProfiles.call_wire hx.hasRate (.fixed a) (.fixed u) s

omit [Slate] f in
private lemma skid {d : Deck X Y n} {p q x y} (e : d.Played p x) (k : d.Played q y) :
    ExponentialCallBound (b.screen.display x) (b.screen.display y) (energy X.rate (q.lim-p.lim)) := by
  obtain ⟨a,rfl⟩ := e
  obtain ⟨u,rfl⟩ := k
  rw [show b.screen.display a.track = _ from h.toRealizesProfiles.eq_pick a,
    show b.screen.display u.track = _ from h.toRealizesProfiles.eq_pick u]
  exact h.toRealizesProfiles.skid d hx.hasRate p q

private lemma decay_flag (a u c d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    call (C.flag X g a u) (C.flag X g c d) s ≤
      let r := dist (C.flag X g a u) (C.flag X g c d)
      2 * r * Real.exp (-s / r) := by
  rw [h.call_flag f hx]
  apply (HeightGroup.strictMono_liftH (H := OAI.Analysis.RealGerm b.U)).le_iff_le.mp
  have fr := h.toRealizesProfiles.shiny.frame_solo hx g
  erw [(fr _).call (fr _)]
  have k := h.skid hx (plays_solo X g (a,u)) (plays_solo X g (c,d))
  rw [Course.lim_fixed,Course.lim_fixed,one_energy,← mul_add,
    ← dist_flag_sq f hx g c d a u, dist_comm] at k
  simpa only [Real.sqrt_sq dist_nonneg] using k.decay (sq_nonneg _) hs

-- As in the ridge formula in `Schanuel.GHZ.Ridges`, but with asymmetric endpoints.
open GHZ.Apartment

private lemma hale {a b' d : ℝ} (ad : a ≤ d) (db : d ≤ b') (p : I) (hp : (p:ℝ) ≤ 1/2) :
    chord (C.ghz X a a ⊠ C.ghz X b' b')
      (run (shear X g) (C.ghz X a a ⊠ C.ghz X d d)) p =
    C.ghz X a (a + p * (d-a)) ⊠ C.flag X g (b' - p * (b'-d)) (b' - p * (b'-a)) := by
  let z := (live C).camp X g
  let u : Four := ((a,a),(b',b'))
  let v' : Four := ((a,d),(d,a))
  let w : Four := ((a,a+p*(d-a)),(b'-p*(b'-d),b'-p*(b'-a)))
  have wg (x : Four) (k : x.1.2 ≤ x.2.2) :
      (C.flag X g x.1.1 x.1.2 ⊠ C.flag X g x.2.1 x.2.2).point = z.roof x :=
    (point_live _ (h.laced.pack (val_solo f hx ..) (val_solo f hx ..))).trans
      (f.fixed hx (plays_west X g k))
  have ev : (run (shear X g) (C.flag X g a a ⊠ C.flag X g d d)).point = z.roof v' :=
    (point_live _ (h.laced.relabel _ (h.laced.pack (val_solo f hx ..) (val_solo f hx ..)))).trans
      (f.fixed hx (plays_east X g (x := v') ad ad))
  have k : w.1.2 ≤ w.2.2 := by
    have s := mul_le_mul_of_nonneg_left (sub_le_sub_right db a) p.prop.1
    dsimp [w]
    linarith only [s,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (ad.trans db))]
  have kw : a ≤ a + p*(d-a) := le_add_of_nonneg_right (mul_nonneg p.prop.1 (sub_nonneg.mpr ad))
  rw [← C.flag_diag X g a, ← C.flag_diag X g b', ← C.flag_diag X g d, ← C.flag_of_le X g kw]
  apply Zone.point_injective
  rw [Zone.point_chord, ev]
  exact (congrArg (fun x => chord x (z.roof v') p) (wg u (ad.trans db))).trans (by
    have e : blend u v' p = w := by ext <;> simp [blend,u,v',w] <;> ring
    change chord ((live C).clock _ (twoPos u)) ((live C).clock _ (twoPos v')) p = _
    rw [← f.icy.straight hx, ← two_blend,e]
    exact (wg w k).symm)

omit hx in
lemma flagTemplateLaws : FlagTemplateLaws C where
  armed := h.armed
  val_signed {_} hX g {x y l r} k e _ _ := val_flag f hX g ⟨x,l,k⟩ ⟨y,r,e⟩
  val_oneTap {_} hX {x l} k _ := val_wire f hX ⟨x,l,k⟩
  pack_flag hX hY := h.pack_flag f hX hY
  vol_flag hX := h.vol_flag f hX
  run_ghz e hX := h.run_ghz f hX e
  wing_flag {_} hX {g} := h.wing_flag f hX g
  dist_flag_sq := dist_flag_sq f
  call_wire := h.call_wire f
  decay_flag := h.decay_flag f
  ghz_ctrl := (h.fountain f).ghz_ctrl
  run_wire k hf _ hX t := wire_fixed (val_wire f hX (.fixed t)) k hf
  tap_ctrl {_ _ _ _} hh {_} hy k hf _ := (h.fountain f).tap_ctrl hh hy k hf
  hale := h.hale f

omit f hx in
lemma league_of_spot (k : ∀ X : Safe C.mood, X.Warm → (live C).Spot X) : FlagTemplateLaws C :=
  h.flagTemplateLaws (h.light.shiny k)

end PairingV
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
