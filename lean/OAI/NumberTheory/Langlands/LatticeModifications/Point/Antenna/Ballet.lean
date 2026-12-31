module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Guests
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Precipitate
import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts

/-!
# Ballet

Coordinated sessions over two antennas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


namespace Antenna

open FieldSetup Scope Scope.Quake

variable [GenericKit.{0}] (a a' : Antenna S B b f t)

structure StarsIn {i} (c : a.Center i) (P : SeedPatch (a.s.q i) false) : Prop where
  string : (a.focus c).string false = P.root.center.string false
  label : (a.focus c).label = P.root.addr (a.drift i)

lemma StarsIn.planted {i} {c} {P} (h : a.StarsIn (i := i) c P) :
    Planted ((a.focus c).site false) P (a.drift i) := by
  refine ⟨h.label, SameReduction.via_box_iff.mpr ⟨1,one_pos,?_⟩⟩
  rw [← h.string]
  exact Tags.String.Box.refl ..

variable [VelocityKit.{0}]

def Posters (θ α r : ℝ) : Prop :=
  ∀ {μ} (p : a.Pocket θ α μ) {D} (h : a.s.Wears D) (client : Client b D) {K},
    a.Shelter K → ∀ air n,
    ∃ᶠ u in 𝓝[>] (0:ℝ), ∃ δ > 0,
      ∀ᶠ i in a.s.U.f, ∀ c, a.On i c → ∀ s, p.Qualified client K r s →
        s.skater.proj.hire.RawFits s.skater.proj.g →
        a.Glide h c client s.skater air K n p.L →
        ∀ P, a.StarsIn c P → ∀ e X, a.AdmitsVisits h client P u δ n e X →
          Nonempty (a.Markup h c s u (a.SurfaceNear h client P u δ s.skater))

def Ballerina : Prop :=
  ∀ θ ∈ Set.Ioo (0:ℝ) 1, ∃ α > 0, ∃ r > 0, θ * Real.exp r < 1 ∧ a.Posters θ α r

def Performance (h : a.s.Wears D) (G : Show S f D) (μ : ℝ) (e N : ℕ)
    (V : Set (Offset S.n F)) : Prop :=
  ∃ᶠ u in 𝓝[>] (0:ℝ), ∃ δ > 0, ∀ W > 0,
  ∀ᶠ i in a.s.U.f, ∀ c, a.On i c → ∀ optic : Optic (a.ear i) S (a.s.stock D i),
    (G (a.s.m D i)).Shows t c optic →
    ∀ {τ : Type} (P : τ → SeedPatch (a.s.q i) false) (k : τ), SeedPatch.Distinct P V →
      (∀ j, a.Bordered e N (P j)) → a.StarsIn c (P k) → a.mask = (P k).mask →
        ∀ base loss, μ ≤ loss k →
        a.s.r.Paint h.slot P (a.s.m D i) a.pulseWeight u base W δ loss
          (fun x => Optic.image optic (u*W) (a.s.music D i x))
          (a.s.stock D i).target

def Ballet : Prop :=
  ∀ z μ, a.s.u < μ → ∀ e, ∃ W₀ : ℝ, ∀ (D : Dress), W₀ ≤ D.W →
    ∀ h, a'.s.Wears D → ∀ N V, V ∈ 𝓝 1 →
      ∃ G : Show S f D, a.Good a' G z ∧ a.Performance h G μ e N V

namespace Pocket

variable {a} {μ θ α} (p : a.Pocket θ α μ)
  {client : Client b D} {H : ℝ} (A : a.Arena client H)
  (r : ℝ) (air : a.Airspace)

private lemma performance [HaveLocale]
    {h : a.s.Wears D} {V} {n e N : ℕ} {X} {G : Show S f D}
    (post : a.Posters θ α r)
    (run : ∀ᶠ i in a.s.U.f,
      (∀ c, a.On i c → ((a.focus c).string false).Bounded e →
        p.Session h c A r air V n e X (G (a.s.m D i))) ∧
      ∀ P, a.Bordered (i := i) e N P →
        ∀ {u}, 0 < u → ∀ δ, a.AdmitsVisits h client P u δ n e X) :
    a.Performance h G μ e N V := by
  have pos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  refine ((post p h client A.shelter air n).and_eventually pos).mono ?_
  rintro u ⟨⟨δ,hd,reg⟩,hu⟩
  refine ⟨δ,hd,fun W hw => ?_⟩
  filter_upwards [run,reg,(a.late h).eventually (quote hw p.L)]
    with i run reg q c on optic watch τ P k distinct border star mask base loss ok
  have session := run.1 c on (star.string.symm ▸ (border k).tier)
  intro ι _ count
  refine session.paint (δ := δ) ?_ ok (q _ hu) watch count
  have adm j := run.2 _ (border j) hu δ
  exact ⟨adm,distinct,StarsIn.planted a star,mask,
    fun s l => reg c on s l.2.1 l.2.2 (session.glide s l) _ star _ _ (adm _)⟩

end Pocket

omit [GenericKit] [VelocityKit] in
open Real in
private lemma paint_step [HaveTrajectory] :
    ∀ᶠ m in comap Micro.M atTop, Drifts.Step S m.paintSide := by
  have t : Tendsto Micro.paintSide (comap Micro.M atTop) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6.09)).comp
          (tendsto_log_atTop.comp tendsto_comap))),
        .of_forall fun _ => exp_pos _⟩
  exact t.eventually (Drifts.step S S.okLie.chart_ok.toLocal)

lemma ballet
    [HaveTrajectory] [FeedbackKit] [AgencyAPI] [NegativeAPI] [HaveLocale]
    (law : PerBeam S)
    (back : a.Backed) (back' : a'.Backed) (matchup : a.Matched a')
    (ahead : ∀ i, (a.s.q i).Ahead)
    (ballerina : a.Ballerina) :
    a.Ballet a' := by
  obtain ⟨air⟩ := a.airspace
  obtain ⟨air'⟩ := a'.airspace
  intro z μ gap e
  obtain ⟨θ,hθ,margin⟩ := a.pocket_margin gap
  obtain ⟨α,ha,r,hr,slack,post⟩ := ballerina θ hθ
  obtain ⟨p⟩ := a.fillPocket gap hθ margin ha
  obtain ⟨w₁,make⟩ := a.build_arena air (max (a.lossFloor air) (a'.lossFloor air')) e
  obtain ⟨w₂,stock⟩ := (Precipitate.plenty hr).stocked p
  refine ⟨max w₁ w₂,?_⟩
  intro D large h h' N V hv
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp large
  obtain ⟨client⟩ := Client.exists (show b ∈ D.f by rw [h.face]; exact a.hub)
  obtain ⟨X,hX,admit⟩ := a.admit_all h client e N
  obtain ⟨U,hu,floor⟩ := a.footing h hv
  obtain ⟨A,tight,gl⟩ := make h l₁ client hX hu
  obtain ⟨G,thin,spin⟩ := p.spins A r (h.face ▸ a.sub) (stock l₂ client)
    (D.take.few.mono fun _ few => few _)
  have self : a.Matched a := ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨G,⟨spin.fits z, thin,
    spin.guards law self air (le_max_left ..) back h hθ slack,
    spin.guards law matchup air' (le_max_right ..) back' h' hθ slack⟩,?_⟩
  obtain ⟨n,hn,go⟩ := p.glides A r self air (le_max_left ..) back h (max e N)
  apply p.performance A r air (n := n) (X := X) post
  filter_upwards [go,gl,admit,floor A.shelter tight,
    (a.late h).eventually A.works, (a.late h).eventually spin,
    (a.late h).eventually (paint_step (S := S))]
    with i glide glaze admit floor works spin step
  exact ⟨fun c on bound => ⟨glide c on, glaze c bound, works.2.2.2.2, floor,
    step, S.okLie.chart_ok.one_mem step.pos.le, spin⟩,
    fun P rim _ hu δ => admit (ahead i) P rim hu δ _ hn⟩

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
