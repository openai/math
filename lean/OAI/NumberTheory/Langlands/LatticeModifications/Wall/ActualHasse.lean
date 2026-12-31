module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WardenActual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hasse
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-!
# Testing the Hasse criterion over groups of actual labels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space GD Ordnance Set

set_option autoImplicit false

variable {R : Roster} {S : Shape R} {D : Setting R}

namespace Clasp
variable {c : Clasp S} {O : Screen D S} {h : (O.level : ℕ∞) ≤ c.l}

attribute [local instance] chartedAPI

/-- To get sections on a locus (pulled to Y), it suffices to get
sections on a group of actual loci. Group through any given actual label
(e.g. singleton, or fixing the B coordinates). -/
lemma Delegates.flammable {P : D.D → Prop} (p : c.Delegates O h P)
    (w : c.EveryDay O h)
    (B : Set R.I) {Y : Space R.k} {G : GD Y}
    (a : Charted Y) (f : G.Fresh)
    (i : Y.Pt → (c.markedSpace O h).Pt)
    (o : ∀ δ, IsOpen (i ⁻¹' c.locus O h δ))
    (s : ∀ δ, G.Stable (i ⁻¹' c.locus O h δ))
    (L : EPicR G) (δ y) (hy : i y ∈ c.stratum O h B δ)
    (larger : ∀ d, P d → i y ∈ c.actualStratum O h B d →
      ∃ ds : Set D.D, d ∈ ds ∧
        G.Flammable (i ⁻¹' ⋃ d' ∈ ds, c.actualLocus O h d') L y) :
    G.Flammable (i ⁻¹' c.locus O h δ) L y := by
  obtain ⟨d,pd,e,h'⟩ := p δ
  obtain ⟨ds,m,p⟩ := larger d pd ((h' B).subset hy)
  let u := i ⁻¹' ⋃ d' ∈ ds, c.actualLocus O h d'
  have op : IsOpen u := by
    simp only [u,w.locus,preimage_iUnion]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => o _
  have st : G.Stable u := by
    simp only [u,w.locus,preimage_iUnion]
    exact Stable.iUnion fun _ => Stable.iUnion fun _ => s _
  apply LitOn.flammable _ (s δ) (c.stratum_subset O h B δ hy)
  apply (p.lit f a op.isLocallyClosed st).subset
  exact fun _ h => ⟨mem_iUnion₂_of_mem m (e.subset h.1), h.2⟩

variable {A : Ordnance S} (c : Clasp S) (X : A.Rig)
  (e : (X.O.level : ℕ∞) ≤ c.l) (s : Set X.farm.special.space.Pt)

abbrev grateSpot :=
  ptMap (c.wall X e) ∘ ptMap (c.pane X e s)

/-- Version of the Hasse hypothesis with actual labels. Test on each actual
locus (or on the union with any other actual loci). -/
def PassesActual (B : Set R.I) (L : EPicR (X.farm.special.gd.red s)) (d : A.D.D) : Prop :=
  ∀ y, c.grateSpot X e s y ∈ c.actualStratum X.screen e B d →
    ∃ ds : Set A.D.D, d ∈ ds ∧
      (c.grate X e s).Flammable
        (c.grateSpot X e s ⁻¹' ⋃ d' ∈ ds, c.actualLocus X.screen e d')
        (EPicR.pull (c.grateMap X e s) L) y

lemma passes_of_actual (B : Set R.I) (L : EPicR (X.farm.special.gd.red s))
    (cs : IsClosed s) (st : X.farm.special.gd.Stable s)
    (t : c.Tempered X e B) (w : c.EveryDay X.screen e)
    {P : A.D.D → Prop} (p : c.Delegates X.screen e P)
    (k : ∀ d, P d → c.PassesActual X e s B L d) :
    c.Passes X e s B L := by
  intro δ y hy
  have l := (cs.preimage (continuous_ptMap (c.leave X e))).isLocallyClosed
  exact p.flammable w B (t.charted.red l)
    (t.fresh.red t.charted (st.preimage (c.leaveMap X e)) l)
    (c.grateSpot X e s)
    (fun δ => (t.taut.isOpen_home δ).preimage (continuous_ptMap _))
    (fun δ => (t.taut.stable_home δ).preimage (redMap ..)) _ δ y hy
    (fun d pd => k d pd y)

end Clasp
open Filter

theorem ActualLaw.passes (law : ActualLaw S) (few : FewDays S)
    {A : Ordnance S} (wind : ∀ U : Subgroup R.JAll, IsOpen (U : Set R.JAll) → Gust A.D U)
    {X : A.Rig} (t : X.Temperate)
    {s : Set X.farm.special.space.Pt} (cs : IsClosed s) (st : X.farm.special.gd.Stable s)
    {L : EPicR (X.farm.special.gd.red s)} {B : Set R.I}
    (pass : ∃ᶠ a in atTop, ∀ d, ∀ᶠ q in Eon.high,
      ∀ (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l),
        h.brooch.Tempered X e B → h.brooch.PassesActual X e s B L d) :
    ∃ (a : ℕ) (q : Eon) (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l),
      h.brooch.Tempered X e B ∧ h.brooch.Passes X e s B L := by
  obtain ⟨a, n, f⟩ := (pass.and_eventually (t B)).exists
  have v : X.screen.Valid := X.nice.layer
  have g := few.delegates (B := B) (a := a) v
    (fun _ h e d => h.brooch.Tempered X e B → h.brooch.PassesActual X e s B L d) n
  obtain ⟨q,z,h,e,u⟩ := (g.and f).exists
  have w := law.everyDay v h e (wind _ (law.op h))
  exact ⟨_,_,_,_,u,h.brooch.passes_of_actual X e s B L cs st u w (z h e w) (fun _ k => k u)⟩

theorem ActualLaw.hasFuel (law : ActualLaw S) (few : FewDays S)
    {A : Ordnance S} (wind : ∀ U : Subgroup R.JAll, IsOpen (U : Set R.JAll) → Gust A.D U)
    {X : A.Rig} (t : X.Temperate)
    {s : Set X.farm.special.space.Pt} (cs : IsClosed s) (st : X.farm.special.gd.Stable s)
    {L : EPicR (X.farm.special.gd.red s)} (r : RealCoeff.Rational L)
    (pass : ∀ B : Set R.I, ∃ᶠ a in atTop, ∀ d, ∀ᶠ q in Eon.high,
      ∀ (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l),
        h.brooch.Tempered X e B → h.brooch.PassesActual X e s B L d) :
    X.HasFuel s L := by
  exact ⟨r, fun B => law.passes few wind t cs st (pass B)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
