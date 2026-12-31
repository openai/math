module

public import OAI.NumberTheory.Langlands.Till
public import OAI.NumberTheory.Langlands.Probe.Repaint
public import OAI.NumberTheory.Langlands.Wind
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Ultraproduct price transport

Assume a family of complete prices, a BUP K of coefficients matched to them,
and take their probe prices at any fixed parameter. Can take any matched
BUP L on probes; in particular K.panel (see Till).
We show

* `L.Projects K`: matched ultraproduct of probes → probes in
  ultraproduct via BUP.sendD.
* `K.project` displays price directly!
* Objectwise `m.spool` transfers price signatures (`DSeries.Stamp`)
  for any probe family in pointwise Bulk.

Both mesh (integer) and full (rational).
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BUP

open _root_.CategoryTheory DG Probe Filter Topology Euler

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {ι : Type} {K : BUP U C} {G : Type} [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G] {d : ι → ℕ}

variable [Law] [U.CI]

/-- Matched fare with completeness. -/
abbrev Matches.firm {s : Series U C} (m : K.Matches s) :
    {p : Price K.cat.triCat // p.Complete} :=
  ⟨m.fare, m.complete⟩

/-- Tests through the projection. -/
abbrev glances (K : BUP U C) (L : BUP U (fun i => Probe.cat G d (C i))) (x : ι → G) :
    L.cat.triCat ⥤ K.cat.triCat :=
  (K.project G d L).h ⋙ tests G d _ x

omit [Law] [U.CI] in
lemma glances_exact {L : BUP U (fun i => Probe.cat G d (C i))} (x) :
    TriCat.Exact (K.glances L x) :=
  (K.project G d L).exact.comp (eval_exact ..)


section Plane

variable {L : BUP U (fun i => Probe.cat G d (C i))}
  {P : Prices C} {V : Prices (fun i => Probe.cat G d (C i))}

namespace MatchesNow

variable (m : K.MatchesNow P) (n : L.MatchesNow V)
   (t : Till V P (fun i => tests G d (C i)))
include m n t

lemma projects_of_till : L.Projects K := by
  have h := m.of_till t
  have b := fun y (x : L.Bulk y) => h.bulk.mpr (n.bulk.mp x)
  exact m.projects n.valid b (fun _ u w => (h.neg (b _ u)).mpr ((n.neg u).mp w))

private lemma record (X : L.cat.Obj) :
    ∃ y, (series U V).Stamp n.fare y X ∧
      ∀ x, (series U P).Stamp m.fare (fun i => (tests G d (C i) x).obj (y i))
        ((K.glances L x).obj X) := by
  obtain ⟨y, ⟨e⟩⟩ := n.valid.exists_rep X
  refine ⟨y.1, (n.stamp y).of_iso e, fun x => ?_⟩
  have b := (m.of_till t).bulk.mpr (n.bulk.mp y.2)
  obtain ⟨j⟩ := (m.projects_of_till n t).iso m y b
  exact (m.stamp ⟨_, b x⟩).of_iso
    ((tests G d _ x).mapIso j.symm ≪≫ (K.glances L x).mapIso e)

lemma glance_mass (x) :
    ∃ c : ℝ, 0 < c ∧ ∀ X, m.fare.mass ((K.glances L x).obj X) ≤ c * n.fare.mass X := by
  obtain ⟨c,a,b⟩ := t.eval_mass x
  refine ⟨c,a,fun X => ?_⟩
  obtain ⟨y,v,w⟩ := m.record n t X
  exact v.transport_mass (F := fun i => tests G d (C i) x) (w x) (Eventually.of_forall b)

lemma glance_ge (x) (δ : ℝ)
    (g : ∀ i, ∀ ⦃p X⦄, (V i).Ge p X → (P i).Ge (p-δ) ((tests G d _ x).obj X))
    {p X} (e : n.fare.Ge p X) :
    m.fare.Ge (p-δ) ((K.glances L x).obj X) := by
  obtain ⟨c,-,b⟩ := t.eval_mass x
  obtain ⟨y,v,w⟩ := m.record n t X
  exact v.transport_ge (F := fun i => tests G d (C i) x) (w x)
    (Eventually.of_forall fun i => t.exact i x) (Eventually.of_forall b)
    (Eventually.of_forall g) e

lemma glance_low (x) (δ : ℝ)
    (g : ∀ i, ∀ ⦃p X⦄, (V i).Low p X → (P i).Low (p+δ) ((tests G d _ x).obj X))
    {p X} (e : n.fare.Low p X) :
    m.fare.Low (p+δ) ((K.glances L x).obj X) := by
  obtain ⟨c,-,b⟩ := t.eval_mass x
  obtain ⟨y,v,w⟩ := m.record n t X
  exact v.transport_low (F := fun i => tests G d (C i) x) (w x)
    (Eventually.of_forall fun i => t.exact i x) (Eventually.of_forall b)
    (Eventually.of_forall g) e

lemma glance_Z [Fintype ι] (z) (nodes : BoxPt d → ι → G)
    (g : ∀ i X, (V i).Z X =
      palette d z (fun j => (P i).Z ((tests G d _ (nodes j)).obj X))) (X) :
    n.fare.Z X =
      palette d z (fun j => m.fare.Z ((K.glances L (nodes j)).obj X)) := by
  classical
  obtain ⟨y,v,w⟩ := m.record n t X
  rw [palette_sum]
  apply tendsto_nhds_unique_of_eventuallyEq v.tendsto_Z
    (tendsto_finsetSum _ (fun j _ => ((w (nodes j)).tendsto_Z).const_mul _))
  refine Eventually.of_forall fun i => ?_
  exact (g i _).trans (palette_sum ..)

end MatchesNow
end Plane


variable [Fintype ι] {z : ι → ℂ}

omit [Law] [U.CI] in
lemma _root_.OAI.NumberTheory.Langlands.Price.continuousOn_of_cost {A : TriCat.{0}} {J : Type*} [TopologicalSpace J]
    {S : Set J} (cost : J → J → ℝ) (c : ∀ w ∈ S, ContinuousAt (fun p => cost p.1 p.2) (w,w))
    (zero : ∀ w, cost w w = 0)
    (R : J → Price A)
    (g : ∀ ⦃u w⦄, u ∈ S → w ∈ S → (R u).Close (R w) (cost u w)) :
    ContinuousOn R S := by
  intro w hw
  refine Price.tendsto_iff.mpr (fun ε hε => ?_)
  have t : Tendsto (fun x => cost w x) (𝓝[S] w) (𝓝 (cost w w)) :=
    (c _ hw).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  rw [zero] at t
  filter_upwards [eventually_mem_nhdsWithin, t.eventually (gt_mem_nhds hε)] with u hu h
  exact (g hw hu).mono h.le

lemma MatchesNow.exists_roaming (d : ι → ℕ) (V : (ι → ℂ) → Prices C)
    (m : K.MatchesNow (V z)) (hz : z ∈ upper)
    (c : ∀ ⦃u w⦄, u ∈ upper → w ∈ upper → ∀ i, (V u i).Close (V w i) (motion d u w)) :
    ∃ R : (ι → ℂ) → Price K.cat.triCat,
      (∀ w, (R w).Complete) ∧ ContinuousOn R upper ∧
      ∀ w ∈ upper, ∃ n : K.MatchesNow (V w), R w = n.fare := by
  classical
  have run : ∀ w ∈ upper, K.MatchesNow (V w) := fun _ h =>
    m.of_close (Eventually.of_forall (c hz h))
  let R (w) := if h : w ∈ upper then (run w h).fare else m.fare
  have eq : ∀ w, ∀ h : w ∈ upper, R w = (run w h).fare := fun _ h => dite_eq_left h
  refine ⟨R, fun w => ?_, ?_, fun w h => ⟨_, eq w h⟩⟩
  · unfold R
    split
    · exact (run w ‹_›).complete
    · exact m.complete
  refine Price.continuousOn_of_cost (motion d) (fun _ h => continuousAt_motion d h h)
    (motion_self d) R (fun w u hw hu => ?_)
  rw [eq u hu, eq w hw]
  exact (run w hw).fare_close (run u hu) (Eventually.of_forall (c hw hu))

omit [Law] [U.CI] [Fintype ι] in
/-- Projection is literal, and a price display. -/
structure Reports (K : BUP U C) (L : BUP U (fun i => Probe.cat G d (C i)))
    (V : Price L.cat.triCat) (W : Price (Probe.cat G d K.cat).triCat) : Prop where
  projects : L.Projects K
  display : V.Display W (K.project G d L).h

omit [Law] [U.CI] [Fintype ι] in
lemma Reports.shows {L : BUP U (fun i => Probe.cat G d (C i))} {V W}
    (r : K.Reports L V W) :
    (K.project G d L).Shows V W 1 :=
  DMap.shows_one.mpr r.display

omit [Fintype ι] in
lemma Reports.stamp {s : Series U C} (m : K.Matches s)
    {t : Series U (fun i => Probe.cat G d (C i))} (n : (K.panel G d).Matches t) {W}
    (r : K.Reports (K.panel G d) n.fare W) {X} (b : (K.panel G d).Bulk X) :
    t.Stamp W X (m.spool X b) :=
  ((n.stamp ⟨X,b⟩).display r.display).of_iso (r.projects.iso m _ b).some


namespace MatchesNow

variable [Price.Brody] {P : Firms C} (m : K.MatchesNow P.plain)

section Rational

variable [PricingAPI] [FundingAPI] [ComparisonAPI]

lemma reports_rational (hz : z ∈ upper)
    {L : BUP U (fun i => Probe.cat ℚ d (C i))}
    (n : L.MatchesNow (P.rational d z)) :
    K.Reports L n.fare (Probe.price d m.firm z) := by
  obtain ⟨R, cp, c, run⟩ := n.exists_roaming d (P.rational d) hz
    (fun _ _ hu hw i => (Probe.model d (P i)).toView.close hu hw)
  have g := Probe.model d m.firm
  have charge (u) (hu : u ∈ upper) (X) :
      (R u).Z X = (Probe.price d m.firm u).Z ((K.project ℚ d L).obj X) := by
    obtain ⟨a, eq⟩ := run u hu
    rw [eq,g.toView.palette hu]
    exact m.glance_Z a (P.rational_till d hu) u sample
      (fun i => (Probe.model d (P i)).toView.palette hu) X
  have v : View d (K.glances L) m.fare R := by
    refine ⟨glances_exact, cp, c, fun X => ?_, ?_, ?_, ?_⟩
    · obtain ⟨p,deg,b,fee⟩ := g.charge ((K.project ℚ d L).obj X)
      exact ⟨p,deg,b,fun u hu => (charge u hu X).trans (fee u hu)⟩
    · intro u p X hu x
      obtain ⟨a, eq⟩ := run u hu
      rw [eq]
      exact fun h => m.glance_ge a (P.rational_till d hu) x _
        (fun i _ _ => (Probe.model d (P i)).eval_ge hu x) h

    · intro u p X hu x
      obtain ⟨a, eq⟩ := run u hu
      rw [eq]
      exact fun h => m.glance_low a (P.rational_till d hu) x _
        (fun i _ _ => (Probe.model d (P i)).eval_low hu x) h
    · intro u hu x
      obtain ⟨a, eq⟩ := run u hu
      rw [eq]
      exact m.glance_mass a (P.rational_till d hu) x
  have disp : (R z).Display _ (K.project ℚ d L).h :=
    v.display g _ ⟨_,⟨Iso.refl _⟩⟩ (fun _ _ => .refl ..) hz
  obtain ⟨_, eq⟩ := run z hz
  rw [eq] at disp
  exact ⟨m.projects_of_till n (P.rational_till d hz), disp⟩

lemma spool_rational (hz : z ∈ upper) {X} (b : (K.panel ℚ d).Bulk X) :
    (series U (P.rational d z)).Stamp (Probe.price d m.firm z) X (m.spool X b) :=
  let n := m.panel_rational d hz
  (m.reports_rational hz n).stamp m n b

end Rational


section Integer

variable [ForecastAPI] [Price.RelationAPI]

lemma reports_integer (hz : z ∈ upper)
    {L : BUP U (fun i => Probe.cat ℤ d (C i))}
    (n : L.MatchesNow (P.integer d z)) :
    K.Reports L n.fare (meshPrice d m.firm z) := by
  obtain ⟨R, cp, c, run⟩ := n.exists_roaming d (P.integer d) hz
    (fun _ _ hu hw i => (meshForecast d (P i)).toBanner.close hu hw)
  have g := meshForecast d m.firm
  have charge (u) (hu : u ∈ upper) (X) :
      (R u).Z X = (meshPrice d m.firm u).Z ((K.project ℤ d L).obj X) := by
    obtain ⟨a, eq⟩ := run u hu
    rw [eq,g.palette hu]
    exact m.glance_Z a (P.integer_till d hu) u (fun j i => (j i : ℕ))
      (fun i => (meshForecast d (P i)).palette hu) X
  have v : Survey d (K.glances L) m.fare R 0 := by
    refine ⟨⟨glances_exact, cp, c, fun X => ?_⟩, ?_, ?_⟩
    · obtain ⟨p,deg,b,fee⟩ := g.charge ((K.project ℤ d L).obj X)
      exact ⟨p,deg,b,fun u hu => (charge u hu X).trans (fee u hu)⟩
    · intro u hu
      obtain ⟨a, eq⟩ := run u hu
      rw [eq, neg_zero, slide_zero]
      constructor
      · intro p X x j hj h
        rw [sub_sub]
        exact m.glance_ge a (P.integer_till d hu) _ _
          (fun i _ _ t => by rw [← sub_sub]; exact ((meshForecast d (P i)).issue hu).ge x hj t) h

      · intro p X x j hj h
        rw [add_assoc]
        exact m.glance_low a (P.integer_till d hu) _ _
          (fun i _ _ t => by
            rw [← add_assoc]
            exact ((meshForecast d (P i)).issue hu).low x hj t) h
    · intro u hu x
      obtain ⟨a, eq⟩ := run u hu
      rw [eq]
      exact m.glance_mass a (P.integer_till d hu) x
  have disp :=
    Stitch.display (F := (K.project ℤ d L).rep) (fun _ _ => .refl ..) v g hz
  obtain ⟨_, eq⟩ := run z hz
  rw [eq] at disp
  exact ⟨m.projects_of_till n (P.integer_till d hz), disp⟩

lemma spool_integer (hz : z ∈ upper) {X} (b : (K.panel ℤ d).Bulk X) :
    (series U (P.integer d z)).Stamp (meshPrice d m.firm z) X (m.spool X b) :=
  let n := m.panel_integer d hz
  (m.reports_integer hz n).stamp m n b

end Integer
end MatchesNow
end OAI.NumberTheory.Langlands.BUP
