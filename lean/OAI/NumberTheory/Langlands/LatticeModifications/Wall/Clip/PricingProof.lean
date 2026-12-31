module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Pricing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Gallery

/-!
Pricing. Geometry plugs a gallery into the exhibits from tickets to
yield both rendering (via sights) and financing (via credit). All
marked trading rules then follow.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory _root_.WittVector

section
variable {k : Type} [CommRing k] {X Y Z : Space k} {H : GD X}

abbrev classMap : Pic X →+ EPicR (GD.discrete X) :=
  RealCoeff.of.comp Pic.quiet.toAddMonoidHom

abbrev quiet (L : QC.Line X) := EPicR.cls L.quiet

lemma classMap_cls (L : QC.Line X) : classMap L.cls = quiet L :=
  congrArg RealCoeff.of (Pic.quiet_cls L)

lemma quiet_dual (L : QC.Line X) : quiet L.dual = -quiet L := by
  rw [← classMap_cls, L.cls_dual, map_neg, classMap_cls]

lemma quiet_triangle {f : X ⟶ Y} (m : H.Map (GD.discrete Y) f)
    {g : X ⟶ Z} (n : H.Map (GD.discrete Z) g)
    (i : Z ⟶ Y) (s : g ≫ i = f) (L : QC.Line Y) :
    EPicR.pull n (quiet (L.pull i)) = EPicR.pull m (quiet L) := by
  rw [← discrete_triangle m n i s, quiet, quiet,
    L.quiet_pull ((GD.discrete Y).fromDiscrete i), ← EPicR.pull_cls]

lemma mute_act (M : QC X) {A} {x y : X A} {a}
    (e : (GD.discrete X).Edge a x y) (h : X.map (𝟙 A) x = y)
    (v : M.obj x) :
    M.mute.act e v = M.map (𝟙 _) h v := by
  obtain ⟨rfl, rfl⟩ := e
  exact (M.map_id _ _).symm

end

variable {R : Roster} {S : Shape R} {Z : Space (WittVector R.p R.k)}

lemma credit_desk {X : Space R.k} [AmpleAPI] {β : Type} [Fintype β]
    (M : QC X) (hm : M.IsFinite)
    (L : β → QC.Line X)
    (h : ∃ A, Ample A ∧ ∃ r : β → ℤ, A.cls = ∑ j, r j • (L j).cls) :
    ∃ r, Credit (quiet ∘ deskE M L) r := by
  obtain ⟨T, hT, r, e⟩ := credit_int M hm L h
  -- Twist O(1) by enough horizontal classes for weak positivity.
  have w : classMap T.cls ∈ (GD.discrete _).weak := by
    rw [classMap_cls]; exact weak_generated T.quiet hT
  simp only [e, map_sub, map_sum, map_zsmul, classMap_cls] at w
  refine ⟨(fun j => r j), ?_⟩
  simp only [Credit, weight, Int.cast_smul_eq_zsmul]
  exact w

namespace PointsTo
variable {Y : Space R.k} {H : GD Y}
  {Q : QC Z} {g : Y ⟶ Z.baseChange constantCoeff}
  {m : H.Map (GD.discrete _) g} {l : ELine H}
  (p : PointsTo Q g m l)

lemma class_route :
    EPicR.pull p.routeMap (quiet (ProjB.O1 (residue Q))) = EPicR.cls l := by
  rw [quiet, EPicR.pull_cls]
  refine congrArg RealCoeff.of (ELine.cls_eq (EQC.mkIso p.iso ?_))
  intro A y y' a e w
  have := mute_act (Grass.Q (residue Q) 1) (e.push p.routeMap)
    (((ProjB (residue Q)).map_id _).trans (p.edge e)) w
  exact (congrArg (p.iso.hom.app y') this).trans (p.iso_edge e w)

end PointsTo

variable {Seal : Setting R → Type} {j : S.Panel} {b : Book Z j Seal} {bare : Brocade S}
  {D : Space R.k} {i : D ⟶ Z.baseChange constantCoeff}
  {I : QIdeal Z} {L : S.Panel → QC.Line (Z.baseChange constantCoeff)}

namespace Gallery
variable (g : Gallery S I i L)
  {A : Ordnance S} {c : Seal A.D} {c₀ : bare.Seal A.D} {n : ℕ+}
  {U : Set A.D.Stone} {X : A.Rig} [ChartedAPI R.k] [LandAPI S]
  (s : Season b bare A c c₀ n (panels S L))

include g s

lemma sights (t : Ticket b I A c n U X) :
    X.farm.Sights t.fee (deskD i L) X.farm.panelPay := by
  have := g.sheaf
  obtain ⟨l, hl⟩ := s.land t
  obtain ⟨f, e⟩ := g.lift _ hl
  let m := throughMono l.map e g.cuts.defines.mono
  refine ⟨f, m, ?_⟩
  intro j
  rw [← EPicR.pull_cls]
  exact (quiet_triangle l.map m i e (L j)).trans (l.gets j)

lemma payoff (t : Ticket b I A c n U X) :
    Nonempty (Payoff t (quiet ∘ deskE g.Q₁ L)) := by
  have := g.sheaf
  obtain ⟨l, ⟨p⟩⟩ := s.lift_rest t g.m g.image
  refine ⟨⟨p.route, p.routeMap, fun j => ?_, ?_⟩⟩
  · exact (quiet_triangle l.map p.routeMap g.π rfl (L j)).trans (l.gets j)
  · change EPicR.pull p.routeMap (quiet (ProjB.O1 _).dual) = _
    -- Desk.none is O(-1); O(1) pulls back to O(-fee).
    rw [Ticket.fee, Face.cl_line, class_dual, quiet_dual, map_neg, p.class_route]

lemma renders (climb : Ladders A) (κ : ℝ) (goal : Goal S Seal) (form : Form S) :
    ((offer b I κ).market goal form).Renders bare A c c₀ n
      (deskD i L) (deskE g.Q₁ L) := by
  intro V hv
  obtain ⟨Y, ⟨t⟩⟩ := s.issue_ticket g.fg climb hv
  refine ⟨Y, t.fee, t.rest, ⟨t, rfl⟩, ?_, t.residual (s.day Y), g.sights s t, ?_⟩
  · rw [Ticket.rest, add_sub_cancel]
    exact s.priced t.parcel
  · obtain ⟨p⟩ := g.payoff s t
    refine ⟨p.g, p.map, fun j => ?_⟩
    rw [← EPicR.pull_cls]
    cases j with
    | some j => exact p.panel j
    | none => exact p.fee

end Gallery

lemma smaller (r : S.Panel → ℝ) (δ : ℝ) :
    ∃ κ, 0 < κ ∧ (0 < δ → κ ≤ δ) ∧ S.ValidWidth (S.principal - κ • r) := by
  by_cases h : 0 < δ
  · obtain ⟨κ, a, b, d⟩ := shrink r h
    exact ⟨κ, a, fun _ => b, d⟩
  · obtain ⟨κ, a, _, d⟩ := shrink r one_pos
    exact ⟨κ, a, fun g => (h g).elim, d⟩

lemma ladders [Crewed.ClimbLaw S] {A : Ordnance S} (u : A.Usable) : Ladders A :=
  fun X I fg eq h => X.principalize u.exactOnly I fg eq (fun x => h x)

variable [Crewed.ClimbLaw S] [ChartedAPI R.k] [LandAPI S] [AmpleAPI]

lemma Gallery.verdict (g : Gallery S I i L) (bare : Brocade S) (b : Book Z j Seal) :
    ∃ q : Quote S Seal, 0 < q.aperture ∧
      ∀ goal form, Verdict I i L bare b q g.Q₁ goal form := by
  obtain ⟨r, cr⟩ := credit_desk _ g.finite _ g.shine
  obtain ⟨κ, hk, ha, hd⟩ := smaller r bare.aperture
  refine ⟨offer b I κ, hk, fun goal form => ⟨?_, ?_⟩⟩
  · intro _ _ _ _ _ _ _
    exact portable I κ goal form
  · intro A c c₀ n u epoch trade assets honest
    have s : Season b bare A c c₀ n (panels S L) := ⟨epoch.body, trade, assets⟩
    refine ⟨s.deal epoch (ladders u) g.fg goal form honest hk ?_,
      g.renders s (ladders u) κ goal form⟩
    intro _ _ t
    obtain ⟨p⟩ := g.payoff s t
    exact p.funded s cr hk.le (ha trade.pos) hd

public lemma pricing [Rialto.CourtAPI] [Grass.API] : PricingAPI S where
  prices z idx bare _ _ b := by
    obtain ⟨g⟩ := gallery z idx
    obtain ⟨q, h, v⟩ := g.verdict bare b
    exact ⟨q, h, g.Q₁, g.m₁, g.cuts, v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
