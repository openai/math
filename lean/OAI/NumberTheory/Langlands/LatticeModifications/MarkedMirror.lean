module

public import OAI.NumberTheory.Langlands.LatticeModifications.LoftOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
public import OAI.NumberTheory.Langlands.LatticeModifications.EditLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelNormalization.Panel

/-!
# A check for calibration of marker operations

Here: verify by finite Lang branch spaces, free digit lifts,
digit-normalized orientations.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Mirror
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]


open _root_.OAI.NumberTheory.Langlands.Witt

/-- Equations and core dictionary to read all the perfect-family checks
as concrete lattices, gauges, jets. -/
structure Glass (A : CommAlgCat.{0} k) [PerfectRing A p] : Prop where
  lattice : Function.Bijective (Lats.pt : Lats p n E A → latSpace p k n E A)
  maps {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B) (L : Lats p n E A) :
    (L.map φ.hom.toRingHom).pt = (latSpace ..).map φ L.pt
  standard : (Lats.std p n E A).pt = latSpace.std p n E A
  bounded (a : ℕ) (L M : Lats p n E A) : Within a L.pt M.pt ↔ Within a L M
  translated (x : Gauge n E (Ghost p A)) (L : Lats p n E A) :
    (latSpace.ghostAc ..).act (ghostGauge.pt x) L.pt = (L.gauge x).pt
  frobenius (σ : E ≃ E) (L : Lats p n E A) :
    (latSpace.F p k n 1 σ).app L.pt = (Lats.frob 1 σ L).pt

  gallery (w : List (Step n E)) :
    Function.Bijective (Chain.pt : Chain p w A → chain p k w A)
  gauge : Function.Bijective
    (ghostGauge.pt : Gauge n E (Ghost p A) →* ghostGauge p k n E A)
  natural {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B) (x : Gauge n E (Ghost p A)) :
    ghostGauge.pt (Gauge.map (Ghost.map φ.hom.toRingHom) x) =
      (ghostGauge ..).map φ (ghostGauge.pt x)
  shift (σ : E ≃ E) (x : Gauge n E (Ghost p A)) :
    fx σ (ghostGauge.pt x) =
      ghostGauge.pt (Gauge.shiftMap σ (Ghost.map (pfrob A p)) x)

  src (l : ℕ∞) (L : Lats p n E A) (x) :
    (isoJet.src ..).app (isoJet.pt l L x) = L.pt
  tgt (l : ℕ∞) (L : Lats p n E A) (x) :
    (isoJet.tgt ..).app (isoJet.pt l L x) = (L.gauge x).pt
  jet (l : ℕ∞) (L : Lats p n E A) (x) :
    isoJet.ofGauge l L.pt (ghostGauge.pt x) = isoJet.pt l L x
  jet_eq (l : ℕ∞) (L M : Lats p n E A) (x y) :
    isoJet.pt l L x = isoJet.pt l M y ↔ L = M ∧ L.SameJet l x y
  lower {l m : ℕ∞} (le : m ≤ l) (L : Lats p n E A) (x) :
    (isoJet.lower le).app (isoJet.pt l L x) = isoJet.pt m L x
  jet_map (l : ℕ∞) {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B) (L : Lats p n E A)
      (x) :
    (isoJet ..).map φ (isoJet.pt l L x) =
      isoJet.pt l (L.map φ.hom.toRingHom) (Gauge.map (Ghost.map φ.hom.toRingHom) x)
  full (L : Lats p n E A) (x y) (h : L.SameJet ⊤ x y) : x = y

  laurent : Function.Injective (algebraMap (Laurent p A) (Ghost p A))
  finite (x : Gauge n E (Ghost p A)) :
    Commens ((Lats.std p n E A).gauge x) (Lats.std p n E A) ↔
      ∃ y : Gauge n E (Laurent p A), Gauge.map (algebraMap _ _) y = x

  vertex (x : lat p k n A) : (lat.lattice x).pt = x
  residue (x : lat p k n A) : IsBC (lat.residue (lat.pt_lattice x))
  residue_map {B : CommAlgCat.{0} k} [PerfectRing B p]
    {x : lat p k n A} {y : lat p k n B} {L : Lat p n A} {M : Lat p n B}
    (φ : A ⟶ B) (hx : L.pt = x) (hy : M.pt = y) (e : (lat p k n).map φ x = y)
    (v : L.sub) (w : M.sub)
    (h : ∀ i, w.val i = Ghost.map φ.hom.toRingHom (v.val i)) :
    (lat.red p k n).map φ e (lat.residue hx v) = lat.residue hy w
  kernel (s : Step n E) (x : chain p k [s] A) (v) :
    lat.residue (lat.pt_lattice (x.src s.factor)) v ∈
      ((chain.panel ..).app x).pt.kernel ↔
    v.val ∈ (shrinkBy s.grShift (lat.lattice (x.tgt s.factor))).sub

  digits (l : ℕ) :
    Function.Bijective ((perfection.proj p (Teich.basic k n E l)).app (A := A))
  edit {l : ℕ} {T : Space k} {i o : T ⟶ latSpace p k n E}
      (P : isoBundle.Pen l i o) (t : T A) (z : teich p k n E l A)
      (L : Lats p n E A) (x y)
      (a : P.a.app t = isoJet.pt l L x)
      (b : P.b.app t = isoJet.pt l (Lats.std p n E A) y) :
    (P.chart.app (t,z)).val.2 = isoJet.pt l L
      (y * (Gauge.map (algebraMap _ _) (teich.emitGauge z) * x))


/-- The perfect-family equations determine comparisons of these spaces. -/
structure Clear : Prop where
  lat :
    Zariski (latSpace p k n E) ∧ PerfectLocal p (latSpace p k n E)
  gauge :
    Zariski (ghostGauge p k n E) ∧ PerfectLocal p (ghostGauge p k n E)
  gallery (w : List (Step n E)) :
    Zariski (chain p k w) ∧ PerfectLocal p (chain p k w)
  jets (l : ℕ∞) :
    Zariski (isoJet p k n E l) ∧ PerfectLocal p (isoJet p k n E l)
  marked (σ : E ≃ E) (w : List (Step n E)) :
    Zariski (marked p k σ w) ∧ PerfectLocal p (marked p k σ w)
  piece (σ : E ≃ E) (w : List (Step n E)) (a : ℕ) :
    Zariski (bounded p k σ w a) ∧ PerfectLocal p (bounded p k σ w a)
  atlas (σ : E ≃ E) (w : List (Step n E)) (l : ℕ∞) :
    Zariski (uAtlas p k σ w l) ∧ PerfectLocal p (uAtlas p k σ w l)
  branch (σ : E ≃ E) (w : List (Step n E)) (t l : ℕ∞) :
    Zariski (uBranch p k σ w t l) ∧ PerfectLocal p (uBranch p k σ w t l)

structure Represents : Prop where
  exact_match {A : CommAlgCat.{0} k} [PerfectRing A p]
    {σ : E ≃ E} {w : List (Step n E)} {a : ℕ} {t l : ℕ∞}
    (r : MarkRange w a t l) (d : dataSpace p k σ w t l A)
    (hd : (marked.piece p k σ w a).mem d.2.1) :
    (locus ..).mem d ↔ exhibited d
  any_lift {σ : E ≃ E} {w : List (Step n E)} {a : ℕ} {t l : ℕ∞}
    (r : MarkRange w a t l) {A : CommAlgCat.{0} k}
    (d : dataSpace p k σ w t l A) (branch : (locus ..).mem d)
    (hd : (marked.piece p k σ w a).mem d.2.1) (x b : ghostGauge p k n E A)
    (c : d.1.clutch = isoJet.ofGauge l d.1.base b)
    (j : d.2.2 = isoJet.ofGauge t (latSpace.std p n E A) x⁻¹) :
    Witness d x b
  lift_key {σ : E ≃ E} {w : List (Step n E)} {a : ℕ} {t l : ℕ∞}
    (r : MarkRange w a t l) {A : CommAlgCat.{0} k}
    (d : dataSpace p k σ w t l A) (branch : (locus ..).mem d)
    (hd : (marked.piece p k σ w a).mem d.2.1) :
    (isoJet.src ..).app d.2.2 = latSpace.std p n E A

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]


/-- A normalization specifying all the jet orientations. -/
structure Measure : Prop where
  liftable (l : ℕ∞) (hl : 0 < l) {A : CommAlgCat.{0} k}
    [PerfectRing A p] (j : isoJet p k n E l A) :
    ∃ b, j = isoJet.ofGauge l ((isoJet.src ..).app j) b
  framed (l : ℕ) (i o : pt k ⟶ latSpace p k n E) :
    Nonempty (isoBundle.Pen l i o)
  pen : JetDigitIso p k n E
  digit : JetDigitLaw p k n E
  composed : JetOrientationLaws p k n E
  unique_end (l : ℕ) (α : Op (isoJet.ends p k n E l))
    (hα : α.HasDegree (-jetDim n E l : ℤ))
    (lit : ∀ i o : pt k ⟶ latSpace p k n E, α.base (isoBundle.isPullback l i o)
      = isoBundle.orient ..) :
    α = isoJet.orient ..

variable {p k n E} in
/-- Uniqueness characterizations of marker orientation and Lang PD. -/
structure Calibration {σ : E ≃ E} {w : List (Step n E)}
    {a t l : ℕ} (r : MarkRange w a t l)
    {Y : Space k} {f : Y ⟶ marked p k σ w}
    (hf : marked.MapsBounded f a) : Prop where
  -- stabilization by a digit extension (to 2l)
  map_hut : pane r hf (stage_le r) (level_le r) ≫ isoBundle.base .. =
    pb.snd .. ≫ portal ..
  pane_add {A} (y : loft l f (level_le r) A)
    (x b : ghostGauge p k n E A)
    (c : (clasp t l f).app y.val.2 =
      isoJet.ofGauge l ((portal ..).app y.val.2).2 b)
    (j : y.val.1 = isoJet.ofGauge _ (latSpace.std p n E A) x⁻¹) :
    ((pane r hf (stage_le r) (level_le r)).app y).val.2 =
      isoJet.ofGauge l ((portal ..).app y.val.2).2 (fx σ x * b)
  footprint {A} (z : hut l f A) (x : ghostGauge p k n E A)
    (i : z.val.2 = isoJet.ofGauge l z.val.1.2 x) :
    (sill r hf).app z = isoJet.ofGauge t (latSpace.std p n E A) x⁻¹
  cartesian :
    IsPullback (pb.fst ..) (pane r hf (stage_le r) (level_le r))
      (isoJet.lower (level_le r)) (sill r hf)
  -- Both sides use free lift digits.
  digits (β : Op (portal t l f)) :
    β = orient t l f ↔
    β.thenAs ((isoJet.orientLower ..).base (pb.isPullback ..)) rfl =
      (isoBundle.orient ..).thenAs
        ((isoJet.orientLower ..).base cartesian) map_hut
  cap (hy : BRep Y.toPt) (x : Op Y.toPt)
      (α : Op (project t l f)) :
    α = pd t l f x ↔
    (returnLeg.orient ..).thenAs α rfl =
      (x.base (prod.isPullback ..)).thenAs (orient t l f) rfl
  project_ok (hy : BRep Y.toPt) : BRep (project t l f)
  all (hy : BRep Y.toPt) : Op.GradedIso (pd t l f) (wordDim w)

/-- Verification checkpoint for the concrete occurrence of marker PD. -/
structure Fits : Prop where
  clear : Clear p k n E
  concrete (A : CommAlgCat.{0} k) [PerfectRing A p] : Glass p k n E A
  zero : IsIso (isoJet.ends p k n E 0)
  digit_fiber (l : ℕ) :
    BFlat (toPt (Teich.basic k n E l)) (Nat.card (Teich.Index n E l))
  digit_proj (l : ℕ) : BEquiv (perfection.proj p (Teich.basic k n E l))
  fiber (s : Step n E) :
    BFlat (Grass.π (latSpace.red p k n s.factor) s.grRank) s.dim
  gallery (w : List (Step n E)) : (chain.orient p k w).Strong (-wordDim w : ℤ)
  theta (σ : E ≃ E) (w : List (Step n E)) (l : ℕ) :
    (returnLeg.orient w l (latSpace.F p k n 1 σ) (𝟙 _)).Strong
      (-wordDim w + -jetDim n E l : ℤ)

  normalized : PanelNormalization p k n E
  panel_iso (s : Step n E) :
    IsIso (perfection.homLift p (chain.panel p k s))
  panel (s : Step n E) : BEquiv (chain.panel p k s)
  chain : ChainOrientationLaws p k n E
  jets : Measure p k n E
  drop : JetHomotopy p k n E

  represents : Represents p k n E
  proper : MarkProper p k n E
  branch : MarkerAPI p k n E
  orientation : MarkerOrientationLaws p k n E
  test {σ : E ≃ E} {w : List (Step n E)} {a t l : ℕ} (r : MarkRange w a t l)
      {Y : Space k} {f : Y ⟶ marked p k σ w} (hf : marked.MapsBounded f a) :
    Calibration r hf

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Mirror
