module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sundog
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Eclipse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FocusEon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Focus.FocusGate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Cutlass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Locket
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film.Spool
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Parasol

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

open GD Rain Ordnance
variable {R : Roster} {S : Shape R}
  {D : Setting R}


variable [BasicMarkAPI R.p R.k R.n R.E] [ClosedMarkerAPI R.p R.k R.n R.E]

private lemma eclipsed {a} (r : S.Eclipses a)
    (P : Prism R.k) (x : S.atlas ⊤ P.R) (allBasic : Set.univ ⊆ rainBasic P x) :
    ∃ b : Badge S P.R, b.data = x ∧ S.PoleBound b.pole a := by
  have hb (i) : point (S.fileSlot x i) P.star ∈ uAtlas.basic _ _ _ _ _ := by
    obtain ⟨Q,φ,u⟩ := allBasic (Set.mem_univ i)
    have v := S.basic_of_markable _ i u Q.star
    rw [fileSlot,Hom.naturality,point_map,P.star_eq (primeMap φ Q.star)] at v
    exact v
  obtain ⟨_,v⟩ := S.visibility
  obtain ⟨b,rfl,_⟩ := S.visible_badge (VClosed.field P.K) v x hb
  obtain ⟨j,pb⟩ := r _ b
  exact ⟨j • b,rfl,pb⟩

variable [Gutters R] [Rainy R] [ColorAPI R] [WetAPI R]

private lemma firm_spot (aff : IsAffine (S.atlas ⊤))
    {a m} {c : Clasp S} (bow : c.Bow) (F : c.Focus a m)
    (r : S.Eclipses a) : c.Firm Set.univ := by
  refine ⟨bow.branch,fun P x h => ?_,bow.captures (fun _ hv => bow.cameo aff (WetAPI.sp hv).rainDiag)⟩
  obtain ⟨b,rfl,pb⟩ := eclipsed r P x h
  obtain ⟨z,k⟩ := (F.total b).mpr pb
  exact ⟨P,𝟙 _,z,by rw [Space.map_id]; exact F.low k⟩

open Filter
local notation "U" => (Set.univ : Set R.I)

theorem sundog_proof
    [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]
    [ChartDimAPI R.k] [CourtyardAPI R.k]
    [(S.arrow U).Tidy] [(S.arrow U).EchoLaw] [(S.arrow U).PortLaw]
    [Flicker (R.arrow U)]
    (aff : IsAffine (S.atlas ⊤))
    (rain : Rainbows S)
    (chart : ∀ {a} {q : Eon} (h : q.Valid (S.arrow U) a), Charted h.sign)
    (X : Film D S) (ok : X.screen.Valid) (cY : Charted X.Y.space) :
    X.Sundog := by
  rintro s L rat ⟨a,r,dense⟩
  obtain ⟨l,hl⟩ := eventually_atTop.mp (rain.louver U)
  obtain ⟨q,⟨⟨snug,high⟩,u⟩,piece⟩ :=
    ((((Eon.high_snug (S.arrow U) a X.O.level).and (Eon.high_large X.O.level)).and
      (Eon.high_large l)).and (rain.full (O:=X.screen) ok a)).exists
  have h := snug.valid
  let e := ENat.natCast_le_natCast.mpr high.2.2
  obtain ⟨foc⟩ := h.focused snug
  have c : Charted h.brooch.Z :=
    (chart h).pb (S.atlas_pqp _).charted ((S.arrow U).atlas_pqp _).charted _ _
  have k : X.Tempered h.brooch e U :=
    { toOnKey := Film.onKey h (hl _ u.2.2).some (rain.taut ok h e)
      firm := firm_spot aff h.brooch_bow foc r
      chart := c
      charted := cY.pb c (S.atlas_pqp _).charted _ _
      fresh := (X.hearth h.brooch e).act.fresh
      piece := fun _ => piece h e }
  exact ⟨a,q,h,e,k,Clasp.passes_piece k rat a (fun _ => foc.clear k) dense⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
