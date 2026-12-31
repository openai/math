module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScepterWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Swatch

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp Canal _root_.Filter

variable {A : Ordnance S} {σ : Type} [Finite σ] {E : A.Edition σ} {j : ℕ}

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] {i : R.I}

/-- On the target rig: two representatives. -/
structure Serving (E : A.Edition σ) (i : R.I) (j : ℕ) (Y : A.Rig) where
  ok : E.ok Y.cell
  node : Node R.k
  win : Window node (E.q Y.cell)
  sub : win.view.cap ⊆ Y.heath i
  x : Slice win j
  y : Slice win j

abbrev Serving.Filled {Y} (s : Serving E i j Y) :=
  Glazed s.win j s.x.script s.y.script s.x.k s.y.k

def Serving.Ratio {Y} (s : Serving E i j Y) (r : ℚ) :=
  EO.part j (EO.charge (s.win.gaze.kPull s.x.k)) =
    r • EO.part j (EO.charge (s.win.gaze.kPull s.y.k))

variable [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k] [WK.StackAPI R.k]
  (body : A.Body) (v : E.Valid)
  [ScanAPI R]
include v body

lemma serving {r : Reed S} {N : Node R.k} {X : A.Cell r.layer}
    (ok : E.ok X) (vr : r.Valid) (p : Scan A.D r)
    {w : Window N (E.q X)}
    (sub : w.view.cap ⊆ ptMap X.M.special.map ⁻¹' r.layer.reed.heath i)
    (s t : Slice w j) :
    ∀ᶠ Y in atTop, ∃ h : Serving E i j Y,
      (Glazed w j s.script t.script s.k t.k → h.Filled) ∧
      (∀ r : ℚ, EO.part j (EO.charge s.k) = r • EO.part j (EO.charge t.k) → h.Ratio r) ∧
      Straight (dew p) Y.r.scan .id s.tray h.x.tray ∧
      Straight (dew p) Y.r.scan .id t.tray h.y.tray := by
  obtain ⟨Z,z,u⟩ := body.activate p X vr
  filter_upwards [eventually_ge_atTop Z]
  rintro Y ⟨d⟩
  let a := z.trans d.cell
  have e : a.layer.reed.Reads Y.r.scan (dew p) := by
    intro _ _ b c
    apply r.dry_injective
    rw [dry_pick]
    exact u.next d b c
  have n : (refineTo E a).Nice := ⟨body.ok _,fun _ => (v.pull a ok _).symm⟩
  have b := v.up ok a
  have g := (Edition.Into.refl E).token_good body v ok b a
  have H := v.healthy body b
  let W := reach w a
  have m : w.Along W (.refl _) (refineTo E a) := ⟨.ofEq rfl rfl⟩
  have l := send n g H e m s.pay
  have r' := send n g H e m t.pay
  rw [Node.Map.kPull_refl] at l r'
  have ratio (r : ℚ) (eq : EO.part j (EO.charge s.k) = r • EO.part j (EO.charge t.k)) :
      EO.part j (EO.charge (W.gaze.kPull s.k)) = r • EO.part j (EO.charge (W.gaze.kPull t.k)) := by
    rw [← W.gaze.pull_charge, ← W.gaze.pull_charge,
      ← Node.Map.pull_part, ← Node.Map.pull_part, eq, map_smul]
  refine ⟨⟨b, _, W, ?_, ⟨_,_,l.2⟩, ⟨_,_,r'.2⟩⟩,Glazed.send n g H,ratio,l.1,r'.1⟩
  intro y hy
  apply a.layer.reed.heath
  change ptMap a.layer.sp (ptMap Y.cell.M.special.map y) ∈ r.layer.reed.heath i
  erw [← ptMap_comp, ← a.special.over, ptMap_comp]
  refine sub (a := ptMap a.special.map y) ?_
  change ptMap w.f (ptMap _ y) ∈ N.cap
  erw [← ptMap_comp]
  exact hy


variable [ReelBase R] {a l : ℕ}

abbrev NiceDye {D : Setting R} (b : Years S a l) (x : D.Dye Unit) :=
  x.Ok (R.keystone b.val.t) (R.border a)

variable {N : Node.Tower R.k (Years S a l)} (C : Annual E i Unit N)
    [C.city.Wealthy] [Subsingleton R.I] [GlowAPI R] [PastryAPI.{1} R]

lemma serve [R.Valid] (pose : A.D.Portrait) {e} (rim : N.Rim e) (backed : C.city.Backed e)
    (reed : ∀ d, (C.cabinet.r d).Valid)
    (ok : ∀ d Y, E.ok ((C.z d).val Y))
    (sub : ∀ d Y, ((C.z d).win Y).view.cap ⊆
      ptMap ((C.z d).val Y).M.special.map ⁻¹' (C.cabinet.r d).layer.reed.heath i)
    {b} {X : (C.z b).cells} (s t : Slice ((C.z b).win X) j)
    (faces : Node.Faces (e b) j (EO.charge s.k) (EO.charge t.k))
    {x : A.D.Dye Unit} (hx : NiceDye b x) :
    ∀ᶠ Y in atTop, ∃ h : Serving E i j Y, h.Filled ∧
      Straight (pick b i x) Y.r.scan .id s.tray h.x.tray ∧
      Straight (pick b i x) Y.r.scan .id t.tray h.y.tray := by
  obtain ⟨d,Z,f,P,k⟩ := C.city.pastry rim backed s.pay t.pay faces
  have co := R.isCO_keystone b.val.t
  have le : R.keystone d.val.t ≤ R.keystone b.val.t :=
    fun _ hu i hi => J.congruence_anti f.le.1 (hu i hi)
  obtain ⟨y,hy,g⟩ := Setting.Dye.Ok.child hx co le
    (pose _ (R.isCO_keystone _) _ co.isCompact
      (fun _ p _ => R.pitch_compact_coord co.isCompact p _))
  filter_upwards [serving body v (ok d Z) (reed d) (d.2.1.light i y) (sub d Z)
    (raise C f s) (raise C f t)]
  rintro Y ⟨h,p,_,L,H⟩
  exact ⟨h, p ⟨_, k.blend, k.toFilling⟩,
    (straight_raise C f s hx.clear hy.clear g).trans L,
    (straight_raise C f t hx.clear hy.clear g).trans H⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
