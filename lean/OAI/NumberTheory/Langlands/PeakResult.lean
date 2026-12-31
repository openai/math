module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PolishPayload
public import OAI.NumberTheory.Langlands.Vector
public import OAI.NumberTheory.Langlands.AG.Joined
public import OAI.NumberTheory.Langlands.Glide

/-!
# Extending an arena stage by a carrier; sector peak
-/

@[expose] public section

noncomputable section

/-!
## Carrier family for arena returns
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space GD _root_.CategoryTheory
namespace Shape
variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]

/-- A geometric construction in families depending on a tuple of bundles
(e.g., weighted projectivization). It also has a price, ordinarily a linear
combination of distinguished line classes. -/
structure Vessel (S : Shape R) where
  deck {X : Space R.k} (E : S.Panel → QC X) : Space R.k
  proj {X : Space R.k} (E : S.Panel → QC X) : deck E ⟶ X
  fee {X : Space R.k} (E : S.Panel → QC X) : RA (deck E)
  base {X Y : Space R.k} {u : X ⟶ Y} {E : S.Panel → QC X} {F : S.Panel → QC Y}
    (e : ∀ i, (QC.pull u).obj (F i) ≅ E i) :
    ∃ r, IsPullback (proj E) r u (proj F) ∧ RA.pull r (fee F) = fee E
  act {X : Space R.k} {G : GD X} (E : S.Panel → EQC G) : G.Action (proj fun i => (E i).val)
  bill {X : Space R.k} {G : GD X} (E : S.Panel → EQC G) : (act E).gd.lineR
  stain {X : Space R.k} {G : GD X} (E : S.Panel → EQC G) :
    (act E).gd.stain (bill E) = fee _
  move {X Y : Space R.k} {G : GD X} {H : GD Y} {u} {U : G.Map H u}
    {E : S.Panel → EQC G} {F : S.Panel → EQC H}
    (e : ∀ i, (EQC.pull U).obj (F i) ≅ E i) :
    ∃ r, IsPullback (proj _) r u (proj _) ∧
      ∃ h : (act E).Equivariant (act F) U r, linePull h.map (bill F) = bill E


namespace Vessel

open Langlands

abbrev keel (S : Shape R) (i : S.Panel) := (S.cotangent i).eqc

variable {X : Space R.k} {G : GD X}
  (V : S.Vessel)

abbrev floor (E : S.Panel → EQC G) :=
  V.deck (fun i => (E i).val)
abbrev π (E : S.Panel → EQC G) : V.floor E ⟶ X :=
  V.proj _

variable
  {K : S.Pontoon} {W : Space R.k}

/-- Prices compatible over the raw stage. -/
def Fits (v : K.payload.space ⟶ W) (ξ : K.rudder.gd.lineR) : Prop :=
  ∃ (B : S.Panel → EQC (S.gd 1)) (_ : ∀ i, B i ≅ keel S i),
  ∃ (c : V.floor B ⟶ W), IsPullback (V.π B) c (toPt _) (toPt W) ∧
  ∃ (z : S.atlas 1 ×ₛ K.payload.space ⟶ V.floor B)
    (e : K.rudder.Equivariant (V.act B) (refl _) z),
    z ≫ c = prod.snd ≫ v ∧ linePull e.map (V.bill B) = ξ

variable {V} {v : K.payload.space ⟶ W} {ξ : K.rudder.gd.lineR}

/-- Pulling compatibility to any further raw equivariant stage. -/
lemma Fits.prod (h : V.Fits v ξ)
    {u : X ⟶ S.atlas 1} (U : G.Map (S.gd 1) u)
    {E : S.Panel → EQC G} (e : ∀ i, (EQC.pull U).obj (keel S i) ≅ E i) :
    ∃ z : X ×ₛ W ⟶ V.floor E, IsPullback prod.fst z (𝟙 X) (V.π E) ∧
    ∃ e : (K.rudder.whisker U).Equivariant (V.act E) (refl G)
      (prod.map (𝟙 X) v ≫ z), linePull e.map (V.bill E) = K.rudder.lineWhisker U ξ := by
  obtain ⟨B, β, c, sc, t, et, tc, tξ⟩ := h
  obtain ⟨r, sr, er, rξ⟩ := V.move (fun i => (EQC.pull U).mapIso (β i) ≪≫ e i)
  have s : IsPullback (V.π E) (r ≫ c) (toPt _) (toPt W) := sr.paste_vert sc
  obtain ⟨z, zπ, zc⟩ := s.exists_lift prod.fst prod.snd (prod.isPullback X W).w
  refine ⟨z, ?_, ?_⟩
  · refine IsPullback.of_bot ?_ (by rw [zπ, Category.comp_id]) s
    rw [zc, Category.id_comp]
    exact prod.isPullback ..
  let y := prod.map (𝟙 X) v ≫ z
  have yπ {A} (x : (X ×ₛ K.payload.space).obj A) : (V.π E).app (y.app x) = x.1 :=
    congrArg (·.app ((prod.map (𝟙 X) v).app x)) zπ
  have yr {A} (x : (X ×ₛ K.payload.space).obj A) :
      r.app (y.app x) = t.app ((prod.map u (𝟙 _)).app x) := by
    apply sc.app_ext
    · rw [et.over, er.over, yπ]; rfl
    · exact (congrArg (·.app ((prod.map (𝟙 X) v).app x)) zc).trans
        (congrArg (·.app ((prod.map u (𝟙 _)).app x)) tc).symm
  have ey : (K.rudder.whisker U).Equivariant (V.act E) (refl G) y := by
    refine ⟨yπ, fun a x h => sr.app_ext ?_ ?_⟩
    · exact (yπ _).trans (Action.app_act ..).symm
    · rw [yr, (K.rudder.equivariant_whisker U).act, et.act, er.act]
      exact Action.act_congr _ rfl (yr x).symm
  refine ⟨ey, ?_⟩
  rw [← rξ, ← linePull_trans, ← tξ]
  rw [linePull_eq_of_arr (ey.map.trans er.map)
    ((K.rudder.equivariant_whisker U).map.trans et.map)
    (hom_ext fun _ a => Subtype.ext (Prod.ext rfl (yr a.1.2)))]
  exact linePull_trans ..

end Vessel

variable [ChartChow R.k] [Good (pt R.k)]
  [ChainOrientation R.p R.k R.n R.E]
variable {l : ℕ} [NeZero l]

namespace Basin
variable {h : S.Fits 1 l} (D : Basin h)

/-- The tuple on the arena stage. -/
abbrev beam (i : S.Panel) := (QC.pull D.t).obj (D.B.E i)

lemma rank_beam (i) : (D.beam i).HasRank (S.panelDim i) := (D.B.rank i).pull _

abbrev side (i : S.Panel) := (EQC.pull D.F).obj (D.B.trimE i)

def beamSide (i : S.Panel) :
    (QC.pull D.w).obj (D.beam i) ≅ (D.side i).val :=
  (eqToIso (congrArg (fun t => (QC.pull t).obj (D.B.E i)) D.sq.w.symm)) ≪≫
    (QC.pull D.g).mapIso (D.B.leaveE i).symm

def keelSide (i : S.Panel) :
    (EQC.pull D.low).obj (Vessel.keel S i) ≅ (EQC.pull D.U).obj (D.side i) :=
  (EQC.pull D.P).mapIso (D.B.bridgeE h i).symm ≪≫
    eqToIso (by
      change (EQC.pull (D.P.trans (S.bridgeMap h))).obj (D.B.trimE i) =
        (EQC.pull (D.U.trans D.F)).obj (D.B.trimE i)
      suffices ∀ {u v : D.Y ⟶ S.trim 1} (P : D.H.Map (S.street 1) u)
          (Q : D.H.Map (S.street 1) v), u = v → P.arr = Q.arr →
            (EQC.pull P).obj (D.B.trimE i) = (EQC.pull Q).obj (D.B.trimE i) from
          this _ _ D.s.w D.e
      rintro u v ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl)


variable [ChartedAPI R.k] [S.Veranda] [ChartChowAPI R.k] [FlatCyclesAPI R.k]
  [S.SkinAPI]
  {K : S.Pontoon} {W : Space R.k} {v : K.payload.space ⟶ W}
  {ξ : K.rudder.gd.lineR} {V : S.Vessel}

/-- The return, evaluated on the arena-stage full deck. -/
lemma return_of_vessel
    (hp : K.payload.Valid) (hv : K.payload.Mold R.p v) (fit : V.Fits v ξ)
    (flat : BFlat (V.proj D.beam) K.payload.dim) (ha : BProper (V.proj D.beam)) :
    D.Return K ξ (RA.area S.arenaOrient (RA.integral D.α
      (RA.integral (flatOp (V.proj D.beam))
        (Vol.dp (D.d + K.payload.dim) (RA.pull (V.proj _) D.b + V.fee D.beam))))) := by
  obtain ⟨w, sq, ew⟩ := V.base D.beamSide
  let E i := (EQC.pull D.U).obj (D.side i)
  obtain ⟨z, sz, ez, zξ⟩ := fit.prod D.low D.keelSide
  obtain ⟨t, st, et, tξ⟩ := V.move (E := E) (F := D.side) (U := D.U) fun _ => Iso.refl _
  have s : IsPullback prod.fst (z ≫ t) D.u (V.π D.side) := sz.paste_vert st
  refine D.return_of_flat hp hv sq s flat ha (.action _) (ez.map.trans et.map) rfl
    (V.bill D.side) ?_ ?_
  · rw [linePull_trans, tξ, zξ]
  · rw [V.stain, ew]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Basin

/-!
## Weighted-projective carrier; peak return
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open AG Space GD _root_.CategoryTheory Shape

variable {k : Type} [Field k] {X Y : Space k}

lemma _root_.OAI.NumberTheory.Langlands.AG.GD.linePull_iso {G : GD X} {H : GD Y} {f : X ⟶ Y} (F : G.Map H f)
    {L : ELine G} {M : ELine H}
    (e : (M.pull F).sheaf ≅ L.sheaf) :
    linePull F (EPicR.cls M) = EPicR.cls L :=
  (EPicR.pull_cls ..).trans (congrArg RealCoeff.of (ELine.cls_eq e))

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

lemma _root_.OAI.NumberTheory.Langlands.AG.RA.pull_c1_iso (f : X ⟶ Y) {L : QC.Line X} {M : QC.Line Y}
    (e : (M.pull f).sheaf ≅ L.sheaf) :
    RA.pull f (RA.of (c1 M)) = RA.of (c1 L) := by
  rw [RA.pull_of, ← c1_pull, c1_iso e]

open PowerSeries in
lemma scale_map {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (x : R) (A : PowerSeries R) :
    (rescale x A).map g = rescale (g x) (A.map g) := by
  ext; simp [coeff_rescale]

open PowerSeries in
lemma _root_.OAI.NumberTheory.Langlands.AG.segreDual_pull {E : QC Y} (h : E.IsBundle) (f : X ⟶ Y) :
    segreDual ((QC.pull f).obj E) = (segreDual E).map (A.pull f).toRingHom := by
  nth_rw 1 [← mul_one (segreDual _), ← map_one (PowerSeries.map (A.pull f).toRingHom)]
  rw [← segreDual_mul h, map_mul, scale_map, map_neg, map_one, ← totalChern_pull h]
  rw [mul_left_comm, segreDual_mul (h.pull f), mul_one]


variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
namespace Fan
variable (f : Fan S)

/-- WP vessel, priced by scaled height. -/
def peakVessel (j : ℝ) : S.Vessel where
  deck E := WP.space f.w E
  proj E := WP.π f.w E
  fee E := j • WP.xi f.w E f.W
  base e := ⟨_, (WP.Arrow.reindex_pb f.w e).flip,
    by rw [WP.xi, map_smul, map_smul, RA.pull_c1_iso _
      ((WP.Arrow.reindex e).lineIso f.w)]; rfl⟩
  act E := WP.action f.w E
  bill E := j • f.unitSlope • EPicR.cls (WP.eLine f.w E)
  stain E := by rw [map_smul, map_smul, EPicR.cls, stain_cls]; rfl
  move e := ⟨_, (WP.Arrow.reindex_pb f.w (fun i => EQC.under (e i))).flip,
    WP.eEquivariant f.w e, by
      rw [map_smul, map_smul]
      exact congrArg (fun x => j • f.unitSlope • x) (linePull_iso _ (WP.eIso f.w e))⟩

end Fan

variable [ChartChow R.k] [Good (pt R.k)]
  [ChainOrientation R.p R.k R.n R.E]

open PowerSeries in
lemma Shape.Basin.pull_eaves {l : ℕ} [NeZero l] {h : S.Fits 1 l}
    (D : Basin h) (f : Fan S) :
    (D.B.eaves f).map (RA.pull D.t).toRingHom =
      Vol.widthSeries S.panelDim f.speed (DirSpace.s D.beam) := by
  rw [Batan.eaves, Vol.widthSeries, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hs :
      ((segreDual (D.B.E i)).map RA.of.toRingHom).map (RA.pull D.t).toRingHom =
        DirSpace.s D.beam i := by
    rw [DirSpace.s, beam, segreDual_pull (D.B.rank i).isBundle]
    ext n : 1
    simp only [coeff_map]
    exact RA.pull_of ..
  rw [map_mul, map_C, scale_map, hs]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

namespace Fan.Glider
variable [ChartedAPI R.k] [S.Veranda] [ChartChowAPI R.k] [FlatCyclesAPI R.k]
  [S.SkinAPI] [ChowModelAPI R.k] [WP.WPChowAPI R.k] [DirSpace.ResolutionAPI R.k]
  [ProjChowAPI R.k] [S.PeakPayloadAPI]

/-- Ripe glider via WP vessel and the vector cap formula. -/
lemma ripe_of_fits {f : Fan S} (K : f.Glider)
    (fit : ∀ j, (f.peakVessel j).Fits (K := K.pontoon) f.γ (j • K.height)) :
    K.Ripe := by
  intro pos l _ h D j hj
  have c := DirSpace.vector_cap f.w D.rank_beam pos f.W_pos D.d D.b hj
  rw [S.sum_panelDim, show f.w.speed f.W = f.speed from rfl] at c
  rw [Basin.spire, D.pull_eaves, ← c]
  have flat := WP.WPFlatAPI.bflat f.w D.rank_beam
  rw [S.sum_panelDim] at flat
  exact D.return_of_vessel (V := f.peakVessel j) (K := K.pontoon)
    (PeakPayloadAPI.valid f) f.payload_mold (fit j)
    flat (WP.WPFlatAPI.bproper f.w fun i => (D.rank_beam i).isBundle)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Glider

/-!
## Sector peak result
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open _root_.CategoryTheory AG Space GD Shape

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
variable [ChartChow R.k] [Good (pt R.k)]
  [ChainOrientation R.p R.k R.n R.E]

omit [ChartChow R.k] [Good (pt R.k)] [ChainOrientation R.p R.k R.n R.E] in
lemma Fan.Glow.fits {f : Fan S} (g : f.Glow) (j : ℝ) :
    (f.peakVessel j).Fits (K := g.glider.pontoon) f.γ (j • g.glider.height) := by
  refine ⟨S.windrose, S.windroseIso, f.eye, f.pocket_pb, f.showPocket, g.map, f.show_eye, ?_⟩
  change linePull g.map.map (j • f.unitSlope • EPicR.cls (WP.eLine f.w S.windrose)) = _
  rw [map_smul, map_smul, Glider.height]
  exact congrArg (fun x => j • f.unitSlope • x) (EPicR.pull_cls ..)

variable [ChartDimAPI R.k] [S.Veranda] [ChartChowAPI R.k] [FlatCyclesAPI R.k]
  [S.SkinAPI] [ChowModelAPI R.k] [WP.WPChowAPI R.k] [DirSpace.ResolutionAPI R.k]
  [ProjChowAPI R.k] [S.PeakPayloadAPI]

lemma Shape.sectorPeakAPI [WP.API] [AmpleAPI] [TileAPI R.k] :
    S.SectorPeakAPI where
  sector f := f.glow.elim fun g =>
    ⟨_, g.valid, (g.glider.ripe_of_fits g.fits).sector⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
