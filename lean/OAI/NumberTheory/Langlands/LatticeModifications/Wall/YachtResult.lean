module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harbor
public import OAI.NumberTheory.Langlands.PeakResult
public import OAI.NumberTheory.Langlands.Skysail
public import OAI.NumberTheory.Langlands.LatticeModifications.BatanContact
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.AG.GD.TilePort
import OAI.NumberTheory.Langlands.AG.RA.Real

/-!
# Yacht calibration by Batan via the direction vessel
-/

@[expose] public section

noncomputable section

/-!
## Direction vessel
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD Shape DirSpace

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]

namespace Fan
variable (f : Fan S)
variable {X Y : Space R.k} {G : GD X} {H : GD Y}

abbrev spark (E : S.Panel → QC X) (i : S.Panel) : QC.Line (peak f.w E) :=
  (O1 E i).pull (WP.π f.w _)

abbrev glowstick (E : S.Panel → EQC G) (i : S.Panel) : ELine (peakAction f.w E).gd :=
  (eO1 E i).pull (stage f.w E).map

def fee (g : S.Panel → ℝ) (j : ℝ) (E : S.Panel → QC X) : RA (peak f.w E) :=
  (∑ i, g i • RA.of (c1 (f.spark E i))) +
    j • WP.xi f.w (flares E) f.W

def ticket (g : S.Panel → ℝ) (j : ℝ) (E : S.Panel → EQC G) : (peakAction f.w E).gd.lineR :=
  (∑ i, g i • EPicR.cls (f.glowstick E i)) +
    j • f.unitSlope • EPicR.cls (peakLine f.w E)

set_option backward.isDefEq.respectTransparency.types false in
lemma stain (g : S.Panel → ℝ) (j : ℝ) (E : S.Panel → EQC G) :
    (peakAction f.w E).gd.stain (f.ticket g j E) =
      f.fee g j (WP.family E) := by
  simp only [ticket, fee, map_add, map_sum, map_smul, EPicR.cls, stain_cls]
  rfl

variable (g : S.Panel → ℝ) (j : ℝ)

lemma pull_fee {u : X ⟶ Y} {E : S.Panel → QC X} {F : S.Panel → QC Y}
    (e : ∀ i, (QC.pull u).obj (F i) ≅ E i) :
    RA.pull (peakReindex f.w e) (f.fee g j F) = f.fee g j E := by
  have s (i : S.Panel) :
      RA.pull (peakReindex f.w e) (RA.of (c1 (f.spark F i))) = RA.of (c1 (f.spark E i)) :=
    RA.pull_c1_iso _ ((QC.pull (WP.π f.w _)).mapIso (reindexIso e i))
  simp only [fee, map_add, map_sum, map_smul, s, WP.xi]
  rw [RA.pull_c1_iso _ (peakIso f.w e)]

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k] in
lemma pull_ticket {u : X ⟶ Y} {U : G.Map H u}
    {E : S.Panel → EQC G} {F : S.Panel → EQC H}
    (e : ∀ i, (EQC.pull U).obj (F i) ≅ E i) :
    linePull (peakMotion f.w e).map (f.ticket g j F) = f.ticket g j E := by
  have s (i : S.Panel) :
      linePull (peakMotion f.w e).map (EPicR.cls (f.glowstick F i)) =
        EPicR.cls (f.glowstick E i) :=
    linePull_iso _ ((EQC.pull (stage f.w E).map).mapIso (sparkIso e i))
  simp only [ticket, map_add, map_sum, map_smul, s]
  rw [linePull_iso _ (peakLineIso f.w e)]

def brig : S.Vessel where
  deck E := peak f.w E
  proj E := peakProj f.w E
  fee E := f.fee g j E
  base e := ⟨_, (peakReindex_pb f.w e).flip, f.pull_fee g j e⟩
  act E := peakAction f.w E
  bill E := f.ticket g j E
  stain E := f.stain g j E
  move e := ⟨_, (peakReindex_pb f.w _).flip, peakMotion f.w e, f.pull_ticket g j e⟩

namespace Skysail
variable {f} (s : f.Skysail)

abbrev pontoon : S.Pontoon := ⟨f.yachtLoad, s.hull⟩

def coupon : s.hull.gd.lineR :=
  linePull s.hully.map (f.ticket g j S.shoots)

lemma fits : (f.brig g j).Fits (K := s.pontoon) f.yachtProj (s.coupon g j) :=
  ⟨S.shoots, fun _ => Iso.refl _, f.canopyDown, f.canopyDown_pb.flip,
    f.showCanopy, s.hully, rfl, rfl⟩

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k] in
lemma hullBill (jib : f.Jib) (hj : ∀ j, jib.V j = red f j) (p : S.Panel → ℝ) :
    (s.wrap jib hj).hullBill p g j =
      linePull s.hull.map (S.widthPrice p) + s.coupon g j := by
  simp only [Wrap.hullBill, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc,
    coupon, ticket, map_add, map_sum, map_smul]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_)
  · intro i _
    exact congrArg (g i • ·) (EPicR.pull_cls s.hully.map (f.glowstick _ i)).symm
  · exact congrArg (fun x => j • f.unitSlope • x)
      (EPicR.pull_cls s.hully.map (peakLine f.w S.shoots)).symm

omit [ChernAPI R.k] in
lemma pierBill (jib : f.Jib) (hj : ∀ j, jib.V j = red f j) (p : S.Panel → ℝ)
    {l : ℕ} (h : (1 : ℕ∞) ≤ l) :
    (s.wrap jib hj).pierBill h p g j =
      (s.pontoon.pier h).hrz h p + s.hull.lineWhisker (S.forgetMap h) (s.coupon g j) := by
  rw [Wrap.pierBill, s.hullBill]
  change s.hull.lineWhisker (S.forgetMap h) _ = _
  rw [map_add]
  refine congrArg (· + _) ?_
  exact (linePull_trans (s.hull.equivariant_whisker (S.forgetMap h)).map s.hull.map _).symm.trans
    (linePull_trans (s.pontoon.pier h).actor (S.forgetMap h) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Skysail

/-!
## Calibrated contact dial
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD Shape DirSpace

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]

open Vol

lemma continuous_deg_dp {A E : Type*} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (u : E →ₗ[ℝ] A) (v : A →ₗ[ℝ] ℝ) (n : ℕ) :
    Continuous (fun x => v (dp n (u x))) := by
  simp only [dp, map_smul]
  suffices Continuous (fun x => v (u x ^ n)) from this.const_smul ((n.factorial : ℝ)⁻¹)
  let b := Module.finBasis ℝ E
  induction n generalizing v with
  | zero => simp [continuous_const]
  | succ n ih =>
    have e (x : E) : u x ^ (n + 1) =
        ∑ i, b.repr x i • (u (b i) * (u x ^ n)) := by
      rw [pow_succ']
      conv_lhs => lhs; rw [← b.sum_repr x]
      rw [map_sum, Finset.sum_mul]
      simp_rw [map_smul, smul_mul_assoc]
    simp only [e, map_sum, map_smul]
    exact continuous_finsetSum _ fun i _ =>
      Continuous.smul (b.coord i).continuous_of_finiteDimensional
        (ih (v ∘ₗ LinearMap.mul ℝ _ (u (b i))))

namespace Shape.Batan
variable [Good (pt R.k)]
variable [ChainOrientation R.p R.k R.n R.E]
  (B : S.Batan) (f : Fan S)

abbrev Face (S : Shape R) := (S.Panel → ℝ) × (S.Panel → ℝ) × ℝ

def ink (x : Face S) : RA (peak f.w B.E) :=
  RA.pull (peakProj f.w B.E) (∑ i, S.signed x.1 i • B.X i) +
    f.fee x.2.1 x.2.2 B.E

def inkLine : Face S →ₗ[ℝ] RA (peak f.w B.E) where
  toFun := B.ink f
  map_add' x y := by
    simp only [ink, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply,
      Fan.fee, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' t x := by
    simp [ink, Fan.fee, smul_add, Finset.smul_sum, mul_smul]

def mark (x : Face S) : ℝ :=
  RA.area S.arenaOrient (RA.integral (flatOp (peakProj f.w B.E))
    (dp (S.dim + S.dim) (B.ink f x)))

variable [WP.WPChowAPI R.k] [FlatBasic R.k] [ProjChowAPI R.k]

def dial (pos : ∀ i, 0 < S.panelDim i) : f.Dial where
  V p g j := B.mark f ⟨p,g,j⟩
  continuous := continuous_deg_dp (B.inkLine f)
    (RA.area S.arenaOrient ∘ₗ RA.integral _) _
  zero c e hd p j hj := by
    have h := peakMass_eq f.w B.rank pos f.W_pos S.dim (∑ i, S.signed p i • B.X i) hj
    refine Eq.trans ?_ ((congrArg (RA.area S.arenaOrient) h).trans
      (B.seriesCap c e hd (S.signed p) f.speed j))
    rw [peakMass,
      show (∑ i : S.Panel, (S.profile i.1).panelDim i.2) = S.dim from S.sum_panelDim]
    simp [mark, ink, Fan.fee]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Batan

/-!
## Nominal yacht calibration
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space GD Shape DirSpace

variable {R : Roster} {S : Shape R}

lemma Shape.sail_rank (S : Shape R) (i : S.Panel) :
    (S.sailForms i).HasRank (S.panelDim i) := by
  have hk : Fintype.card (S.Seat i) = S.panelDim i := Step.card_upperIdx ..
  rw [← hk]
  exact QC.hasRank_column ..

namespace Fan
variable (f : Fan S)

section
variable [Grass.API]

lemma sail_anchor (S : Shape R) : IsScheme (DirSpace S.sailForms) :=
  (wide.stable Representable
    (fun u _ => (OpenImm.of_isIso u).representable)
    Representable.comp (fun h s => Representable.base h s) _ (fun _ => Grass.API.representable_π ..)).scheme

variable [WP.API]

lemma yacht_anchor : IsScheme (peak f.w S.sailForms) := by
  have := sail_anchor S
  exact (WP.geometry f.w (fun i => (O1 _ i).isLine.isBundle)).scheme

lemma skysail : Nonempty f.Skysail := by
  have := sail_anchor S
  have := f.yacht_anchor
  have := (S.atlas_affine 1).scheme
  have := IsScheme.of_pullback S.treeDown_pb
  have := IsScheme.of_pullback f.canopyDown_pb
  have : IsPerfect R.p S.sailSpace := by unfold Shape.sailSpace; infer_instance
  have : IsScheme S.sailSpace := by unfold Shape.sailSpace; infer_instance
  have : IsPerfect R.p f.yacht := by unfold yacht; infer_instance
  have : IsScheme f.yacht := by unfold yacht; infer_instance
  exact f.exists_skysail

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ProjChowAPI R.k] [WP.WPChowAPI R.k]
  [Good (pt R.k)] [FlatCyclesAPI R.k] [ChowModelAPI R.k]
  (pos : ∀ i, 0 < S.panelDim i)

include pos

lemma yacht_mold : f.yachtLoad.Mold R.p f.yachtProj :=
  Payload.polished_mold R.p (S.sum_panelDim ▸ peak_flat f.w S.sail_rank pos)

variable [Grass.API] [WP.API]
  [ChartChow R.k] [ChartedAPI R.k] [ChartChowAPI R.k] [ChartNormalization R.k]

lemma yacht_valid : f.yachtLoad.Valid := by
  have := f.yacht_anchor
  exact Payload.polished_valid R.p (f.yacht_mold pos).flat
    (peak_proper f.w fun i => (S.sail_rank i).isBundle)

variable [ChernAPI R.k] [ChainOrientation R.p R.k R.n R.E]
  [S.Veranda] [PierAPI R] [S.SkinAPI]

namespace Skysail
variable {f} (s : f.Skysail) {l : ℕ} [NeZero l] (h : S.Fits 1 l)
  (B : S.Batan) (p g : S.Panel → ℝ) (j : ℝ)

omit pos [ProjChowAPI R.k] [WP.WPChowAPI R.k] [ChowModelAPI R.k]
  [Grass.API] [WP.API] [ChartNormalization R.k] in
lemma bareReturn {K : S.Pontoon} {W : Space R.k} {v : K.payload.space ⟶ W}
    {ξ : K.rudder.gd.lineR} {V : S.Vessel}
    (hp : K.payload.Valid) (hv : K.payload.Mold R.p v) (fit : V.Fits v ξ)
    (flat : BFlat (V.proj B.E) K.payload.dim) (ha : BProper (V.proj B.E)) :
    (B.basin h p).Return K ξ (RA.area S.arenaOrient (RA.integral (flatOp (V.proj B.E))
        (Vol.dp (S.dim + K.payload.dim)
          (RA.pull (V.proj _) (∑ i, S.signed p i • B.X i) + V.fee B.E)))) := by
  rw [← RA.integral_unit (RA.integral _ _)]
  exact (B.basin h p).return_of_vessel hp hv fit flat ha

lemma value : (B.basin h p).Return s.pontoon (s.coupon g j) (B.mark f (p,g,j)) := by
  have flat := peak_flat f.w B.rank pos
  rw [show (∑ i : S.Panel, (S.profile i.1).panelDim i.2) = S.dim from S.sum_panelDim] at flat
  exact bareReturn h B p (K := s.pontoon) (V := f.brig g j)
    (f.yacht_valid pos) (f.yacht_mold pos) (s.fits g j)
    flat (peak_proper f.w fun i => (B.rank i).isBundle)

variable [TileAPI R.k]

lemma calibrated (jib : f.Jib) (hj : ∀ j, jib.V j = red f j) :
    (s.wrap jib hj).Calibrated (B.dial f pos) := by
  intro l _ h _ t p g j
  have e : (s.wrap jib hj).pierBill h.le p g j =
      (B.basin h p).bill s.pontoon (s.coupon g j) := by
    rw [pierBill, Basin.bill, B.price]
    rfl
  have hp : s.pontoon.payload.Valid := f.yacht_valid pos
  rw [e]
  change (s.pontoon.pier h.le).nominal _ = _
  erw [Payload.Pier.nominal, Pontoon.water _ hp]
  apply s.value pos h B p g j
  · show S.overhead l + ((S.dim + S.dim : ℕ) : ℤ) = (S.overhead l + S.dim) + S.dim
    rw [Nat.cast_add, add_assoc]
  · have v := s.pontoon.pier_valid h.le
    exact t.mem_port ((Veranda.tileBase l).pull _ v.cart (PierAPI.facts v hp).pqp.charted) _

omit pos in
theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.yachtAPI [S.RunningAPI] [S.BatanLaw] : S.YachtAPI where
  valid h f := f.yacht_valid h
  calibrated h rk f := by
    obtain ⟨B⟩ := BatanLaw.exists_batan rk
    obtain ⟨j, hj, v⟩ := RunningAPI.exists_running h f
    obtain ⟨s⟩ := f.skysail
    exact ⟨_, _, v, s.calibrated h B j (congrFun hj)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Skysail
