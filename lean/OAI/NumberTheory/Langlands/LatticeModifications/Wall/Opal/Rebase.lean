module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Transit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.ShadowPlan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Stage

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Opal

open _root_.CategoryTheory AG Space Ordnance

variable {R : Roster} {S : Shape R} {A B : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ] {d : Dial S σ} {w : Dial S τ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {e : ℕ+}

open _root_.Filter WT Lamp Mint Lab

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R] {i : R.I} {j : ℕ} {k : (S.profile i).Aux → ℕ}
    {rad : ℕ} {W : Input S i rad}
    {u : Plan (A.usingLabels B.D) d i j k W}
    {P : B.D.Batch} {K : Finset ℤ} {v : ℤ}

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]

lemma ShadowPlan.carries [LandAPI S] [ChartedAPI R.k] [ScanAPI R] [PlateauAPI R]
    (r : ShadowPlan B e w f u)
    (a : (A.usingLabels B.D).Body) (b : B.Body) (inc : d.Includes w f)
    (s : Compact (A.usingLabels B.D) d i j k) (t : Compact B w i j k)
    (m : u.offer.Menu P K v) (c) :
    let z := MarkCH.inject B.D.stepRep W (P.step c)
    (transit A B e d w f).Carries
      (measure (A.usingLabels B.D) d i j k z) (measure B w i j k z) := by
  intro z
  obtain ⟨l,el⟩ : ∃ l : ((A.usingLabels B.D).alcove d).Spot → ℂ,
      measure (A.usingLabels B.D) d i j k z = l := ⟨_,(Quotient.out_eq _).symm⟩
  obtain ⟨o,eo⟩ : ∃ o : (B.alcove w).Spot → ℂ,
      measure B w i j k z = o := ⟨_,(Quotient.out_eq _).symm⟩
  refine ⟨l,o,?_,el,eo⟩
  filter_upwards [s.cooks u m,s.reads u m c el] with X cook₁ read₁
  filter_upwards [t.cooks _ (r.menu m),t.reads _ (r.menu m) c eo] with Y cook₂ read₂

  intro x y i h M
  obtain ⟨m₁⟩ := cook₁ x
  obtain ⟨m₂⟩ := cook₂ y
  erw [read₂ m₂,read₁ m₁]
  obtain ⟨p,rfl⟩ := transit_ship a b inc h
  unfold Offer.plate
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  rw [← r.load p a b inc x y m₁ m₂ n]
  rfl

open Film Euler ChartBook _root_.Topology
open scoped CoeffNorm

/-- Through transit, the measurement after the zoom *is* the shipment
of the measurement before it. -/
structure Rebase (A B : Ordnance S) (e : ℕ+) (d : Dial S σ) (w : Dial S τ)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (i : R.I) (j : ℕ) (k : (S.profile i).Aux → ℕ) :
    Prop where
  channel : Channel (transit A B e d w f) i j k
  step : shipped (transit A B e d w f) i j k = measure B w i j k
  continuous (C : Canvas B.D) {F : Matinee (B.alcove w)} (v : F.Valid) :
    broadcast (transit A B e d w f) i j k C v =
      feature C ((charged R).sign B w i j k) F

theorem Zoom.rebase [Aragon S] [Full S] [LandAPI S] [ChartedAPI R.k] [ScanAPI R]
    [Subsingleton R.I] [R.Valid] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (z : Zoom A B e) (launch : Launch R)
    (a : Roomy (A.usingLabels B.D)) (b : Roomy B) (p : B.D.Portrait)
    (vd : d.Valid) (vw : w.Valid) (inc : d.Includes w f)
    (i : R.I) (j : ℕ) (k : (S.profile i).Aux → ℕ) :
    Rebase A B e d w f i j k := by
  let := launch.plateau
  have s := launch.compact a p vd i j k
  have t := launch.compact b p vw i j k
  have h : Channel (transit A B e d w f) i j k :=
    ⟨s,scaffold a.body a.armed vd,scaffold b.body b.armed vw,
      transit_good a.body b.body inc z⟩
  have step : shipped (transit A B e d w f) i j k = measure B w i j k := by
    apply MarkCH.inject_ext
    intro rad W weight
    refine (s.shipped h.sa h.pg _).unique ?_ h.pg h.sa
    obtain ⟨u⟩ := s.plans W
    obtain ⟨r⟩ := z.shadowPlan b.body vw inc u
    obtain ⟨P,c,rfl,m⟩ := s.menus u weight
    exact r.carries a.body b.body inc s t m c
  refine ⟨h,step,?_⟩

  intro C F v
  have room := (launch.sound (b.ready p)).room _ vw i j k
  apply MarkCH.inject_ext
  intro rad W y
  refine C.embark_dense.induction_on y ?_ ?_
  · apply isClosed_eq
    · exact h.continuous (A := A.usingLabels B.D) C v W
    · exact room.feature_continuous C v W
  intro weight
  refine (h.step (A := A.usingLabels B.D) C v W weight).trans ?_
  rw [step]
  exact t.feature_step h.sb room v C W weight

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
