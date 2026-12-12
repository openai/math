module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostCertificate
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DilationCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers

/-!
# Certificates: passing to a common cover

For the upstairs convention we can use a common finite cover, and
pass to the stipulated normalized costs by the cargo and ticket
laws. Then each operation just requires the ordinary (upstairs)
inequality.

Compare also the payment arguments in `Pay` using ClosedRealization
(primitive convention, cusps), reused here.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Stamp

open SurfaceMetric SurfaceEnergy Expo OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal

variable {U S : Type} [TopologicalSpace U] [TopologicalSpace S] {p : U → S}

section

variable {X Y : Type 1} [MetricSpace X] [MetricSpace Y]
  {ρ : Rep (deck p) X} {τ : Rep (deck p) Y}

omit [TopologicalSpace S] in
lemma eqv {i : X → Y} {f : U → X} (he : Equivariant ρ f)
    (hs : ∀ x, Square ρ τ i (f x)) :
    Equivariant τ (i ∘ f) :=
  fun γ x => (congrArg i (he γ x)).trans (hs x γ)

lemma tame [WSpace X] [WSpace Y] {Ω : Expo p} {i : X → Y} {f : U → X}
    (hτ : Mark τ) {c : NNReal} (hi : LipschitzWith c i)
    (hf : Ω.Tame ρ f) (hs : ∀ x, Square ρ τ i (f x)) :
    Ω.Tame τ (i ∘ f) :=
  ⟨hτ.finite, hτ.w, eqv hf.eqv hs, Regular.post hf.span hi⟩

end

section Index

variable {X Y Z : Type 1}
  [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y] [MetricSpace Z] [WSpace Z]
  {ρ : Rep (deck p) X} {τ : Rep (deck p) Y} {μ : Rep (deck p) Z}
  [ChartedSpace ℂ U] [IsSurface U] [ChartedSpace ℂ S] [IsSurface S] [Hoist]

lemma Base.three (hp : Base p) (hρ : Mark ρ) (hτ : Mark τ) (hμ : Mark μ) :
    ∃ r : Roof p, r.ψ.ker ≤ ρ.ker ∧ r.ψ.ker ≤ τ.ker ∧ r.ψ.ker ≤ μ.ker := by
  have := hρ.finite
  have := hτ.finite
  have := hμ.finite
  simpa only [le_inf_iff] using Hoist.small_roof hp.reg hp.hol hp.cap
    (ρ.ker ⊓ (τ.ker ⊓ μ.ker)) inferInstance

end Index

variable
  {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
  {Y : Type 1} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
  [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
  {Z : Type 1} [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
  [WSpace Z] [Space Z] [DiskSpace Z] [PureSpace Z]
  {ρ : Rep (deck p) X} {τ : Rep (deck p) Y} {μ : Rep (deck p) Z}

section Cover

variable [ChartedSpace ℂ U] [IsSurface U] [ChartedSpace ℂ S] [IsSurface S]

section Fields
omit [Nonempty X]
variable [Cargo.{1}]

lemma Base.cost (hp : Base p) (hρ : Mark ρ) : TrivializationCostLaw ρ :=
  Cargo.law hp.reg hp.hol hp.cap hρ.w hρ.finite

lemma Carries.up {f : U → X} {c} (hf : Carries ρ f c)
    (hp : Base p) (hρ : Mark ρ) (r : Roof p) (hr : r.ψ.ker ≤ ρ.ker) :
    ∃ F, Hold F ∧ (∀ x, F (r.cap.ι (r.q x)) = f x) ∧ cost F / Nat.card (deck r.b) = c := by
  obtain ⟨_, _, hv, rfl⟩ := hf.aboard
  exact (hp.cost hρ).roof hf.eqv hv r hr

lemma descend {f : U → X}
    (hp : Base p) (hρ : Mark ρ) (r : Roof p) (hr : r.ψ.ker ≤ ρ.ker)
    (he : Equivariant ρ f)
    {F : r.cap.X → X} (hF : Hold F)
    (hl : ∀ x, F (r.cap.ι (r.q x)) = f x) :
    Carries ρ f (cost F / Nat.card (deck r.b)) :=
  ⟨he, (hp.cost hρ).of_roof r he hr hF hl⟩

end Fields

section Tickets
variable {I : Type} [Finite I] {P : I → Port S} {x : I → U} {r : Roof p}

/-- All disks on a roof, with centers read using specified deck transformations. -/
structure Rack (P : I → Port S) (x : I → U) (r : Roof p) where
  K : Type
  [finite : Finite K]
  Q : K → Port r.cap.X
  σ : K → I
  relay : Relay r.cap r.b P Q σ
  seat : K → deck p
  center (j) : (Q j).center = r.cap.ι (r.q ((seat j).val (x (σ j))))

attribute [local instance] Rack.finite

def read (w : Rack P x r) (ρ : Rep (deck p) X) (a : I → X) (j : w.K) : X :=
  ρ (w.seat j) (a (w.σ j))

variable [Ticket.{1}]

lemma ticket_law (hp : Base p) (hP : Legal P) (hx : ∀ j, p (x j) = (P j).center)
    (hρ : Mark ρ) (a : I → X) :
    ConfigurationCostLaw ρ P x a :=
  Ticket.law a hp.reg hp.hol hp.cap hρ.w hρ.finite hP hx

lemma rack (hp : Base p) (hP : Legal P) (hx : ∀ j, p (x j) = (P j).center)
    (hρ : Mark ρ) (a : I → X) (hr : r.ψ.ker ≤ ρ.ker) :
    Nonempty (Rack P x r) := by
  obtain ⟨K, _, Q, σ, _, hw, hs⟩ := (ticket_law hp hP hx hρ a).send_roof r hr
  choose seat ht using hs
  exact ⟨⟨K, Q, σ, hw, seat, fun j => (ht j).1⟩⟩

lemma Rack.cost (w : Rack P x r)
    (hp : Base p) (hP : Legal P) (hx : ∀ j, p (x j) = (P j).center)
    (hρ : Mark ρ) (hr : r.ψ.ker ≤ ρ.ker) (a : I → X) :
    fare ρ P x a = fee w.Q (read w ρ a) / Nat.card (deck r.b) :=
  (ticket_law hp hP hx hρ a).fare_roof r hr w.relay (fun j => ⟨_, w.center j, rfl⟩)

omit [IsSurface S] [IsSurface U] [Ticket.{1}] [Finite I]
  [CompleteSpace X] [Nonempty X] [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
  [CompleteSpace Y] [Nonempty Y] [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y] in
lemma Rack.post (w : Rack P x r) {i : X → Y} {a : I → X}
    (h : ∀ j, Square ρ τ i (a j)) :
    read w τ (i ∘ a) = i ∘ read w ρ a :=
  funext fun j => (h (w.σ j) _).symm

end Tickets
end Cover

attribute [local instance] Rack.finite
section Solutions

variable [MeshCosts.Tablet.{1}] [Plate.{1,1}] [ClosedRealization.{1,1}]
variable [Hoist] [Cargo.{1}] [Ticket.{1}]

lemma drop_certificate {i : X → Y} (hi : LipschitzWith 1 i)
    (hc : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] (d : ℕ), Invoice.Drop S d i) :
    Drop i where
  ordinary := hc
  holes hp _ _ _ _ hP hx _ _ hρ hτ a he := by
    obtain ⟨r,h₁,h₂,-⟩ := hp.three hρ hτ hτ
    obtain ⟨w⟩ := rack hp hP hx hρ a h₁
    rw [w.cost hp hP hx hρ h₁, w.cost hp hP hx hτ h₂, w.post he]
    exact (hc _ _).hole w.relay.legal _
  covers hp _ _ hρ hτ _ _ hf he := by
    obtain ⟨r,h₁,h₂,-⟩ := hp.three hρ hτ hτ
    obtain ⟨_,hF,hf',rfl⟩ := hf.up hp hρ r h₁
    obtain ⟨hiF, h⟩ := (hc _ (Nat.card (deck r.b))).field hF
    exact ⟨_, descend hp hτ r h₂ (eqv hf.eqv he) hiF (fun x => congrArg i (hf' x)), h⟩
  expo hτ _ hf he :=
    let h := tame hτ hi hf he
    ⟨h, hf.cash_drop hi (fun _ => hc _ _) h⟩

lemma split_certificate {i : X → Y} {k : X → Z}
    (hi : LipschitzWith 1 i) (hk : LipschitzWith 1 k)
    (hc : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [IsSurface S] [CompactSpace S] (d : ℕ), Invoice.Split S d i k) :
    Split i k where
  ordinary := hc
  holes hp _ _ _ _ hP hx _ _ _ hρ hτ hμ a he he' := by
    obtain ⟨r,h₁,h₂,h₃⟩ := hp.three hρ hτ hμ
    obtain ⟨w⟩ := rack hp hP hx hρ a h₁
    rw [w.cost hp hP hx hρ h₁, w.cost hp hP hx hτ h₂, w.cost hp hP hx hμ h₃,
      w.post he, w.post he']
    exact (hc _ _).hole w.relay.legal _
  covers hp _ _ _ hρ hτ hμ _ _ hf he he' := by
    obtain ⟨r,h₁,h₂,h₃⟩ := hp.three hρ hτ hμ
    obtain ⟨_,hF,hf',rfl⟩ := hf.up hp hρ r h₁
    obtain ⟨hiF,hkF,h⟩ := (hc _ (Nat.card (deck r.b))).field hF
    exact ⟨_, _, descend hp hτ r h₂ (eqv hf.eqv he) hiF (fun x => congrArg i (hf' x)),
      descend hp hμ r h₃ (eqv hf.eqv he') hkF (fun x => congrArg k (hf' x)), h⟩
  expo hτ hμ _ hf he he' :=
    let h := tame hτ hi hf he
    let h' := tame hμ hk hf he'
    ⟨h, h', hf.cash_split hi hk (fun _ => hc _ _) h h'⟩

omit [ClosedRealization.{1,1}] in
lemma scale_certificate [ScalePricing.{1,1}] (i : X → Y) (hi : WMap i)
    {c : ℝ} (hc : 0 < c)
    (hd : ∀ x y, dist (i x) (i y) = c * dist x y) :
    Scale i c where
  ordinary := ScalePricing.scale i hi hc hd
  holes hp _ _ _ _ hP hx _ _ hρ hτ a he := by
    obtain ⟨r,h₁,h₂,-⟩ := hp.three hρ hτ hτ
    obtain ⟨w⟩ := rack hp hP hx hρ a h₁
    rw [w.cost hp hP hx hρ h₁, w.cost hp hP hx hτ h₂, w.post he]
    exact (ScalePricing.scale i hi hc hd _ _).hole w.relay.legal _
  covers hp _ _ hρ hτ _ _ hf he := by
    obtain ⟨r,h₁,h₂,-⟩ := hp.three hρ hτ hτ
    obtain ⟨_,hF,hf',rfl⟩ := hf.up hp hρ r h₁
    obtain ⟨hiF, h⟩ := (ScalePricing.scale i hi hc hd _ (Nat.card (deck r.b))).field hF
    rw [← h]
    exact descend hp hτ r h₂ (eqv hf.eqv he) hiF (fun x => congrArg i (hf' x))
  expo hτ _ hf he :=
    let h := tame hτ (c := ⟨_, hc.le⟩) (.of_dist_le_mul fun _ _ => (hd _ _).le) hf he
    ⟨h, hf.cash_scale hi hc.le hd h⟩

lemma pair_certificate [PairPricing.{1,1,1}] (i : X → Y → Z) (hi : WMap₂ i)
    (hd : ∀ a b x y, dist (i a x) (i b y) ^ 2 = dist a b ^ 2 + dist x y ^ 2) :
    Pair i where
  ordinary := PairPricing.pair i hi hd
  holes hp _ _ _ _ hP hx ρ τ μ hρ hτ hμ a b he := by
    obtain ⟨r,h₁,h₂,h₃⟩ := hp.three hρ hτ hμ
    obtain ⟨w⟩ := rack hp hP hx hρ a h₁
    have post : read w μ (fun k => i (a k) (b k)) =
        fun j => i (read w ρ a j) (read w τ b j) :=
      funext fun j => (he (w.σ j) _).symm
    rw [w.cost hp hP hx hρ h₁, w.cost hp hP hx hτ h₂, w.cost hp hP hx hμ h₃, post]
    exact (PairPricing.pair i hi hd _ _).hole w.relay.legal _ _
  covers hp _ _ _ hρ hτ hμ _ _ _ _ hf hg he := by
    obtain ⟨r,h₁,h₂,h₃⟩ := hp.three hρ hτ hμ
    obtain ⟨_,hF,hf',rfl⟩ := hf.up hp hρ r h₁
    obtain ⟨_,hG,hg',rfl⟩ := hg.up hp hτ r h₂
    obtain ⟨hiF,h⟩ := (PairPricing.pair i hi hd _ (Nat.card (deck r.b))).field hF hG
    rw [← h]
    refine descend hp hμ r h₃ (fun γ x => ?_) hiF (fun x => by rw [hf', hg'])
    rw [hf.eqv, hg.eqv, he x γ]
  expo hμ _ _ hf hg he := by
    refine (fun h => ⟨h, hf.cash_pair hg hi hd h⟩) ⟨hμ.finite, hμ.w, fun γ x => ?_,
      (Regular.pair hf.span hg.span).post (FieldRecovery.pair_lip hd)⟩
    rw [hf.eqv, hg.eqv, he x γ]

end Solutions

public theorem Press.of_prerequisites [PairPricing.{1,1,1}] [ScalePricing.{1,1}]
    [Hoist] [Cargo.{1}] [Ticket.{1}]
    [MeshCosts.Tablet.{1}] [Plate.{1,1}] [ClosedRealization.{1,1}] :
    Press where
  scale := scale_certificate
  pair := pair_certificate
  drop := drop_certificate
  split := split_certificate

end OAI.NumberTheory.Transcendence.PeriodBounds.Stamp
