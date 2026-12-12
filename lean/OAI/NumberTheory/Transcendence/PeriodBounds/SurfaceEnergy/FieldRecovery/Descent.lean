module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LocalMinimality
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.PiecewiseComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DifferentialData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.ClosedEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.EnergyComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LocalMetricEquivalence
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldDistance

/-!
# Descending comparisons

*Arithmetic estimates*, §C.9.

* Closed case: choose any one common trivializing Roof.
  Bounty finiteness and identities compute the upstairs costs
  in terms of downstairs; use Course to compute gap costs on base.
  This descends the closed comparisons. Uniform approach in smooth
  and triangle cases (`Encore`).
* Piece case: CoverSelection for common Mesh; apply PiecewiseMinimality with divided
  costs and integrals upstairs; use chosen invariant primitives
  to compute downstairs instead.
* In both, (C3) re-derived downstairs from (C2).

Carried_charge adapts summation in CoverCosts.Bounty. Related CoverCosts.Oars
(e.g. chordEquivariant, simpler version of field_meet).
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open MetricMesh CoverCosts

universe u

section Closed

lemma turn_eq {S U : Type} {q : U → S} {X : Type*} [MetricSpace X]
    {f g : U → X} {d : S → ℝ} (hd : d ∘ q = gap f g) (t : S → I) :
    turn d t ∘ q = signed f g (t ∘ q) := by
  funext x
  rw [signed, ← hd]
  rfl

lemma rev_gap {S : Type} {X : Type*} [MetricSpace X] (f g : S → X) :
    gap f g = gap g f :=
  funext fun _ => dist_comm _ _

lemma descend_liquid
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
    {q : U → T} (hq : Reg q) (hol : Hol q)
    {F : T → X} (hc : Continuous F)
    {A : Set T} (h : WeakHarmonic (F ∘ q) (q ⁻¹' A)) :
    WeakHarmonic F A := by
  apply WeakHarmonic.of_locally hc.continuousOn
  intro t ht
  obtain ⟨x,rfl⟩ := hq.surj t
  obtain ⟨e,hx,rfl⟩ := hq.cover.isLocalHomeomorph x
  refine ⟨A ∩ e.target, inter_mem (mem_interior_iff_mem_nhds.mp ht)
    (e.open_target.mem_nhds (e.map_source hx)), ?_⟩
  have he : WeakHarmonic ((F ∘ e) ∘ e.symm) (A ∩ e.target) := by
    apply h.comp_hol
    · intro y hy
      simpa only [e.right_inv hy.2] using holAt_symm (e.map_target hy.2) (hol _)
    · intro y hy
      exact mem_preimage.mpr (by rw [e.right_inv hy.2]; exact hy.1)
  exact he.congr (fun y hy => congrArg F (e.right_inv hy.2).symm)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {q : U → S} {r : Roof q}

section

variable {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]

omit [CompactSpace S] in
lemma upstairs [CompactSpace r.T]
    {F G : r.T → X} {f g : U → X}
    (hf : F ∘ r.q = f) (hg : G ∘ r.q = g)
    (hc : Continuous F) (he : Edit q f g) :
    Revision F G := by
  subst f; subst g
  obtain ⟨A,K,ha,hk,hs,hf,e⟩ := he
  have cb := r.b_hol.continuous
  refine ⟨_,_,ha.preimage cb, (hk.isClosed.preimage cb).isCompact, preimage_mono hs, ?_, ?_⟩
  · apply descend_liquid r.q_reg r.q_hol hc
    rw [← preimage_comp, show r.b ∘ r.q = q from funext r.comm]
    exact hf
  · intro t ht
    obtain ⟨x,rfl⟩ := r.q_reg.surj t
    refine @e x ?_
    rw [mem_preimage, ← r.comm x]
    exact ht

end

lemma band_holder [LiftConstruction] [Bounty.{u}] [Rest.{u}]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {ρ : deck q →* (X ≃ᵢ X)} (h : RegularMonodromy ρ)
    {f g : U → X} (hf : roles ρ Hold f) (hg : roles ρ Hold g) (he : Edit q f g) :
    bounty ρ f ≤ bounty ρ g := by
  have bill := Bounty.law h
  obtain ⟨r,hr⟩ := bill.small
  have := LiftConstruction.compact r
  obtain ⟨F,e⟩ := bill.descend hf.1 r hr
  obtain ⟨G,l⟩ := bill.descend hg.1 r hr
  obtain ⟨hF,a⟩ := bill.roof hf.1 hf.2 r hr e
  obtain ⟨hG,b⟩ := bill.roof hg.1 hg.2 r hr l
  rw [a,b]
  exact ENNReal.div_le_div_right
    (Rest.nondecrease hF hG (upstairs (funext e) (funext l) hF.continuous he)) _

section
variable {A D : Type} {Z : Type u} [MetricSpace Z] [Space Z]

def TwistLaw (Lr : (A → ℝ) → Prop) (E : (A → ℝ) → ℝ)
    (spin : (A → ℝ) → (A → ℝ) → ℝ) : Prop :=
  ∀ ⦃d θ⦄, Lr d → Lr θ → Lr (turn d (swivel θ)) →
    (E (turn d (swivel θ)) - E d) / 2 ≤ spin d θ

lemma octave_of_pair
    {q : D → A} {L : (D → Z) → Prop} {Lr : (A → ℝ) → Prop} {Lt : (A → I) → Prop}
    {J J' : (D → Z) → ℝ} {E spin} {K : Set A}
    (h : InterpolationData q L Lr Lt)
    (hw : TwistLaw Lr E spin)
    (pair : ∀ {f g}, L f → L g → ∀ {d}, d ∘ q = gap f g →
      ∀ {t}, Lt t → (∀ x ∈ K, t x = 0) →
      J (meet f g (t ∘ q)) - J f + (J' (meet g f (t ∘ q)) - J' g) ≤
        (E (turn d t) - E d) / 2) :
    PairComparison q L Lr Lt J J' E spin K where
  toInterpolationData := h
  pair := pair
  cut hf hg _ hd _ hl hz := by
    have ht := h.rotate hl
    exact (pair hf hg hd ht hz).trans
      (hw (h.regular hf hg hd) hl (h.interpolate hf hg hd ht).2)
end

section
variable {A D T : Type} {Z : Type u} [MetricSpace Z] {q : D → A} {b : T → A}
  {r : D → T} {f g : D → Z} {F G : T → Z} {d : A → ℝ}

lemma gap_eq (hf : F ∘ r = f) (hg : G ∘ r = g)
    (hd : d ∘ q = gap f g) :
    gap F G ∘ r = d ∘ q := by
  rw [hd, ← hf, ← hg]; rfl

lemma meet_eq [Space Z] (e : ∀ x, b (r x) = q x)
    (hf : F ∘ r = f) (hg : G ∘ r = g) (t : A → I) :
    meet F G (t ∘ b) ∘ r = meet f g (t ∘ q) := by
  subst f; subst g
  funext x
  simp [meet, e]

lemma signed_eq (e : ∀ x, b (r x) = q x)
    (hd : gap F G ∘ r = d ∘ q) (t : A → I) :
    signed F G (t ∘ b) ∘ r = turn d t ∘ q := by
  funext x
  simp [signed, e, show gap F G (r x) = _ from congrFun hd x, turn]
end

class Encore : Prop where
  konzert
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {q : U → S}
      {ρ : deck q →* (X ≃ᵢ X)} (h : RegularMonodromy ρ)
      {L : (U → X) → Prop} {Lr : (S → ℝ) → Prop} {Lt : (S → I) → Prop}
      {E spin}
      (players : InterpolationData q (roles ρ L) Lr Lt)
      (flat : ∀ a : I, Lt (fun _ => a))
      (tw : TwistLaw Lr E spin)
      (energy : ∀ d, Lr d → Priced d ∧ due d = E d)
      (finite : ∀ f, roles ρ L f → Hold f ∧ bounty ρ f ≠ ⊤) :
    FieldMinimality ρ L Lr Lt E spin

theorem Encore.of_prerequisites [LiftConstruction] [Bounty.{u}] [Rest.{u}]
    [Stock] [Fresh] [ExistenceOfSamples.{u}] [ExistenceOfSamples.{0}] [Charge.{u}] [Charge.{0}] [FluxComparison.{u}]
    [Course.{0}] [Spring.{0,0}] :
    Encore.{u} := by
  constructor
  intro S _ _ _ _ U _ _ _ X _ _ _ _ _ _ _ q ρ h L Lr Lt E spin P flat tw energy finite
  let := Fresh.pure
  have bill := Bounty.law h
  obtain ⟨r,hr⟩ := bill.small
  have := LiftConstruction.compact r
  have yard := LiftConstruction.yard h.reg r hr
  let n : ℕ := Nat.card (deck r.b)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr yard.pos

  have read {f F} (hf : roles ρ L f) (he : F ∘ r.q = f) :
      Priced F ∧ due F = n * entry ρ f := by
    obtain ⟨hh,fin⟩ := finite _ hf
    obtain ⟨hF,e⟩ := bill.roof hf.1 hh r hr (F := F) (congrFun he)
    have eq : cost F = n * bounty ρ f := by
      rw [e, mul_comm, ENNReal.div_mul_cancel (Nat.cast_pos.mpr yard.pos).ne' (by simp)]
    refine ⟨⟨hF, eq ▸ ENNReal.mul_ne_top (by simp) fin⟩, ?_⟩
    rw [due, eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, entry]

  have real {d D} (hd : Lr d) (he : D ∘ r.q = d ∘ q) :
      Priced D ∧ due D = n * E d := by
    have eD : D = d ∘ r.b := by
      funext x
      obtain ⟨y,rfl⟩ := yard.r_reg.surj x
      rw [Function.comp_apply, r.comm]
      exact congrFun he y
    obtain ⟨pd, eq⟩ := energy _ hd
    have eqc : cost D = n * cost d := by
      rw [eD]
      exact Course.pull r.b_hol
        (.of_forall fun x => ⟨r.b_finite x, yard.card x⟩) pd.hold
    refine ⟨⟨eD ▸ pd.hold.comp_hol r.b_hol,
      eqc ▸ ENNReal.mul_ne_top (by simp) pd.finite⟩, ?_⟩
    rw [due, eqc, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← eq, due]

  have enter {f} (hf : roles ρ L f) :
      ∃ F, F ∘ r.q = f ∧ Priced F ∧ due F = n * entry ρ f := by
    obtain ⟨F,e⟩ := bill.descend hf.1 r hr
    exact ⟨F, funext e, read hf (funext e)⟩

  refine ⟨octave_of_pair P tw ?_, fun hf => finite _ hf, ?_⟩
  · intro f g hf hg d hd t ht _
    obtain ⟨F,e,hF,vF⟩ := enter hf
    obtain ⟨G,l,hG,vG⟩ := enter hg
    have eq := gap_eq e l hd
    obtain ⟨ha,hs⟩ := P.interpolate hf hg hd ht
    have hb := (P.interpolate hg hf (hd.trans (rev_gap ..)) ht).1
    obtain ⟨pa,va⟩ := read ha (meet_eq r.comm e l t)
    obtain ⟨pb,vb⟩ := read hb (meet_eq r.comm l e t)
    obtain ⟨pd,vd⟩ := real (P.regular hf hg hd) eq
    obtain ⟨ps,vs⟩ := real hs (signed_eq r.comm eq t)
    have a := coupled hF hG pa pb pd ps
    rw [vF,vG,va,vb,vd,vs] at a
    rw [← mul_add, ← mul_sub, ← mul_sub, ← mul_sub, mul_div_assoc] at a
    exact le_trans (le_of_eq (by abel)) (le_of_mul_le_mul_left a hn)
  · intro f g hf hg d hd he
    obtain ⟨F,e,hF,vF⟩ := enter hf
    obtain ⟨G,l,hG,vG⟩ := enter hg
    apply le_of_mul_le_mul_left _ hn
    rw [mul_sub, ← vF, ← vG,
      ← (real (P.regular hf hg hd) (gap_eq e l hd)).2]
    have pt a := (P.interpolate hf hg hd (flat a)).1
    refine minimum.{u} (f := F) (g := G)
      (fun a => (read (pt a) (meet_eq r.comm e l (fun _ => a))).1)
      (fun a => ?_) (upstairs e l hF.hold.continuous he)
    obtain ⟨d',hd'⟩ := P.distance hf (pt a)
    exact (real (P.regular hf (pt a) hd') (gap_eq e (meet_eq r.comm e l (fun _ => a)) hd')).1

end Closed

variable {S U : Type} [TopologicalSpace S] [TopologicalSpace U]
  {q : U → S}

section
variable {X : Type u} [MetricSpace X]
  {ρ : deck q →* (X ≃ᵢ X)}

lemma field_gap (hq : Reg q) {f g : U → X} (hf : Equivariant ρ f) (hg : Equivariant ρ g) :
    ∃ d, d ∘ q = gap f g :=
  ⟨Heat.gap q f g, funext (Heat.gap_apply hq hf hg)⟩

variable [Space X]

omit [TopologicalSpace S] in
lemma field_meet {f g : U → X} (hf : Equivariant ρ f) (hg : Equivariant ρ g)
    (t : S → I) :
    Equivariant ρ (meet f g (t ∘ q)) := by
  intro γ x
  simp [meet, hf γ x, hg γ x, γ.prop x, (ρ γ).isometry.map_chord]

lemma smooth_players [ChartedSpace ℂ S] [IsSurface S]
    [ChartedSpace ℂ U] [IsSurface U] (hq : Reg q) (hol : Hol q) :
    InterpolationData q (roles ρ Lip) Lip Lip where
  distance hf hg := field_gap hq hf.1 hg.1
  regular hf hg _ hd :=
    Lip.descend (hd.symm ▸ gap_lip hf.2 hg.2) hol hq.cover.isLocalHomeomorph hq.surj
  interpolate hf hg _ hd t ht :=
    let hw := ht.comp_hol hol
    ⟨⟨field_meet hf.1 hg.1 t, meet_lip hf.2 hg.2 hw⟩,
      Lip.descend ((turn_eq hd t).symm ▸ signed_lip hf.2 hg.2 hw)
        hol hq.cover.isLocalHomeomorph hq.surj⟩
  rotate hl := tilt_lip hl (swivel_angle _)

variable {ι : Type} {p : ι → ℂ → S} {ℓ : ι → ℂ → U}

omit [TopologicalSpace S] in
lemma tune_lifts (hl : Lifts p q ℓ) {Y : Type*} [PseudoMetricSpace Y] {f : S → Y} :
    PiecewiseLip p f ↔ PiecewiseLip ℓ (f ∘ q) :=
  exists_congr fun _ =>
    ⟨fun h => h.congr (fun i _ hz => congrArg f (hl.eq i hz).symm),
     fun h => h.congr (fun i _ hz => congrArg f (hl.eq i hz))⟩

lemma triangle_players [Finite ι] (hq : Reg q) (hl : Lifts p q ℓ) :
    InterpolationData q (roles ρ (PiecewiseLip ℓ)) (PiecewiseLip p) (PiecewiseLip p) where
  distance hf hg := field_gap hq hf.1 hg.1
  regular hf hg _ hd := (tune_lifts hl).mpr (hd.symm ▸ tune_gap hf.2 hg.2)
  interpolate hf hg _ hd t ht :=
    let hw := (tune_lifts hl).mp ht
    ⟨⟨field_meet hf.1 hg.1 t, tune_meet hf.2 hg.2 hw⟩,
      (tune_lifts hl).mpr ((turn_eq hd t).symm ▸ tune_signed hf.2 hg.2 hw)⟩
  rotate hθ := tune_tilt hθ (swivel_angle _)

omit [TopologicalSpace S] in
lemma triangle_twist [Tune] [MeshCosts.CuspComparison.{0}] [Finite ι]
    {w : Cloth ι} (hw : Cloth.Smooth w) :
    TwistLaw (PiecewiseLip p) (fun d => MeshGluing.charge w (rows p d)) (piecewiseTwist w p) :=
  fun _ _ hd ht hr => tune_twist hw hd ht hr (fun _ => rfl)

end

section

variable {ι : Type} {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
    {T : Type} [TopologicalSpace T]
    {M : Mesh ι} {n : ℕ} {N : Subgroup (deck q)} {b : T → S} {r : U → T}
    {M' : Mesh (ι × Fin n)} {p' : ι × Fin n → ℂ → T}

lemma carries_rim (h : LocalCoverData M p ℓ N n b r M' p') :
    MapsTo b (seam p' M'.rim) (seam p M.rim) := by
  rintro _ ⟨e,he,z,hz,rfl⟩
  exact ⟨_, (h.link.rim e).mpr he, z, hz, (h.sheets.lifts.eq _ (edge_mem _ hz)).symm⟩

lemma carried_charge [Finite ι] [MeshCosts.CuspComparison.{0}]
    (h : LocalCoverData M p ℓ N n b r M' p') (w : Cloth ι)
    {d : S → ℝ} {D : T → ℝ} (he : D ∘ r = d ∘ q) :
    MeshGluing.charge (w ∘ Prod.fst) (rows p' D) = n * MeshGluing.charge w (rows p d) := by
  -- sum like CoverCosts.Bounty's `LocalCoverData.charge`
  have hface (a) : energy ((w ∘ (Prod.fst : _ × Fin n → _)) a) (rows p' D a) patch =
      energy (w a.1) (rows p d a.1) patch := by
    apply MeshCosts.energy_congr _ (w a.1)
    intro z hz
    obtain ⟨x,hx⟩ := h.r_reg.surj (p' a z)
    change D (p' a z) = d ((p ∘ Prod.fst) a z)
    rw [← h.sheets.lifts.eq a hz, Function.comp_apply, ← hx, h.comm]
    exact congrFun he x
  let := Fintype.ofFinite ι
  unfold MeshGluing.charge
  simp_rw [hface]
  simp [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]

variable {X : Type u} [MetricSpace X] [Space X] [Nonempty X] [CompleteSpace X]
    {ρ : deck q →* (X ≃ᵢ X)}

lemma carried_fee [Finite ι] [MeshCosts.Sealed.{u,u}]
    (h : LocalCoverData M p ℓ N n b r M' p')
    {w : Cloth ι} (hw : Cloth.Smooth w)
    {B : Form X} (hB : B.Local) (hb : ∀ γ, B.MapsTo B (ρ γ))
    {f : U → X} {F : T → X}
    (hf : roles ρ (PiecewiseLip ℓ) f) (he : F ∘ r = f) :
    PiecewiseLip p' F ∧
    B.meshJ M' (w ∘ Prod.fst) (rows p' F) = n * B.meshJ M w (rows ℓ f) := by
  have hF (x) : F (r x) = f x := congrFun he x
  obtain ⟨L,hl⟩ := hf.2
  exact ⟨⟨_, (h.lip hf.1 hF _).mpr hl⟩, h.charge hf.1 hF hw hl hB hb⟩

end

lemma band_piece [CoverSelection] [Tune] [MeshCosts.CuspComparison.{0}] [MeshCosts.Sealed.{u,u}] [PiecewiseMinimality.{u}]
    [T2Space S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    (hq : Reg q)
    {ρ : deck q →* (X ≃ᵢ X)} (hs : Finite ρ.range)
    {ι : Type} [Finite ι] {M : Mesh ι} {w : Cloth ι}
      {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
    (hp : M.Presents p) (hw : Cloth.Smooth w) (hl : Lifts p q ℓ)
    {B C : Form X} (hB : B.Valid) (hC : C.Valid)
    (hb : ∀ γ, B.MapsTo B (ρ γ)) (hc : ∀ γ, C.MapsTo C (ρ γ)) :
    PairComparison q (roles ρ (PiecewiseLip ℓ)) (PiecewiseLip p) (PiecewiseLip p)
      (fun f => B.meshJ M w (rows ℓ f)) (fun f => C.meshJ M w (rows ℓ f))
      (fun d => MeshGluing.charge w (rows p d)) (piecewiseTwist w p) (seam p M.rim) := by
  have P := triangle_players (ρ := ρ) hq hl
  obtain ⟨n,T,_,_,b,r,M',p',h⟩ := CoverSelection.choose hp hq hl ρ.ker
  have upstairs := PiecewiseMinimality.piece h.presents
    (g := w ∘ Prod.fst) ⟨fun _ => hw.contDiff _, fun _ => hw.pos _⟩
    hB hC n h.pos

  refine octave_of_pair P (triangle_twist hw) ?_
  intro f g hf hg d hd t ht hz
  obtain ⟨F,e⟩ := h.descend le_rfl hf.1
  obtain ⟨G,l⟩ := h.descend le_rfl hg.1
  have e : F ∘ r = f := funext e
  have l : G ∘ r = g := funext l
  obtain ⟨hF,vF⟩ := carried_fee h hw hB.toLocal hb hf e
  obtain ⟨hG,vG⟩ := carried_fee h hw hC.toLocal hc hg l
  have gap := gap_eq e l hd
  have va := (carried_fee h hw hB.toLocal hb (P.interpolate hf hg hd ht).1
    (meet_eq h.comm e l t)).2
  have vb := (carried_fee h hw hC.toLocal hc
    (P.interpolate hg hf (hd.trans (rev_gap ..)) ht).1
    (meet_eq h.comm l e t)).2
  have ht' : PiecewiseLip p' (t ∘ b) := by
    obtain ⟨_,k⟩ := ht
    exact (tune_lifts h.sheets.lifts).mp ⟨_, fun _ => k _⟩
  have a := upstairs.pair hF hG ht' (fun _ hx => hz _ (carries_rim h hx))
  have cancel (x : ℝ) : n * x / n = x :=
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr h.pos).ne'
  simpa only [va, vb, vF, vG, carried_charge h w gap,
    carried_charge h w (signed_eq h.comm gap t), cancel] using a

theorem Band.of_prerequisites [LiftConstruction] [CoverSelection] [Bounty.{u}]
    [Encore.{u}] [Rest.{u}] [PiecewiseMinimality.{u}]
    [MeshCosts.Sealed.{u,u}] [Tune] [Fresh] [MeshCosts.CuspComparison.{0}]
    [MeshGluing.Principle.{0}] [MeshCosts.Satin.{0}] [MeshCosts.BoundaryRecovery.{0}]
    [ScalarPrimitive] [MeshCosts.Tablet.{0}] [MeshCosts.Wash.{0}]
    (dub : CoverIndependence.{u}) : Band.{u} where
  smooth h := by
    let := Fresh.pure
    refine Encore.konzert h (smooth_players h.reg h.hol) Lip.frozen
      (fun _ _ hd ht hr => twist_total hd ht hr (fun _ => rfl))
      (fun _ hd => ⟨priced hd, due_real hd⟩) ?_
    obtain ⟨B,hB,hb⟩ := dub.invariant h.w h.fin
    exact fun _ hf => ⟨hf.2.hold, ((Bounty.law h).smooth hf.1 hf.2 hB hb).1⟩
  triangle h _ _ _ _ p _ hp hl := by
    let := Fresh.pure
    refine Encore.konzert h (triangle_players h.reg hl) (tune_const p)
      (triangle_twist hp.smooth)
      (fun _ hd => ⟨tune_priced hp hd, tune_real hp hd (fun _ _ _ => rfl)⟩) ?_
    obtain ⟨B,hB,hb⟩ := dub.invariant h.w h.fin
    intro f hf
    obtain ⟨_,lip⟩ := hf.2
    obtain ⟨a,b,_⟩ := (Bounty.law h).mesh hf.1 hp hl lip hB hb
    exact ⟨a,b⟩
  holder := band_holder
  piece := band_piece

/-! ## End steps -/

theorem Stock.of_prerequisites : Stock where
  offer S _ _ _ _ := exists_tame S

theorem Tune.of_prerequisites (pulse : MetricVelocity.Foundations.{0,0}) :
    Tune where
  diff hu _ hf := (pulse.standard_real (by rw [hu.interior_eq]) hf).mono fun _ h => h.1
  formula hf _ := dirichlet_real hf
  area := mapJac_real
  contract hu _ _ _ hg h := by
    filter_upwards [pulse.almost_everywhere (by rw [hu.interior_eq]) hg,
      ae_restrict_mem hu.measurableSet] with z hz zu
    exact dirichlet_mono hz.2 ((hu.eventually_mem zu).mono fun x hx => h x hx z zu)

theorem LocalFieldLaws.of_prerequisites [MeshCosts.Wash.{0}] :
    LocalFieldLaws where
  watts hf := by
    have h := power_spec hf
    have := h.2
    exact ⟨h.1, inferInstance⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
