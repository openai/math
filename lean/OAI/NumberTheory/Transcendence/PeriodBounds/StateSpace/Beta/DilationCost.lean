module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.ClosedModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Budget
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts

/-!
# Finite-monodromy pricing: independence and dilation

Solution infrastructure.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Expo

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal NNReal

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

class Plate.{u,v} : Prop where
  scale {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p)
      {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
      {Y : Type v} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      {ρ : deck p →* (X ≃ᵢ X)} (hρ : Finite ρ.range) {B : Form X} (hB : B.Valid)
      (hm : ∀ γ, B.MapsTo B (ρ γ))
      {τ : deck p →* (Y ≃ᵢ Y)} (hτ : Finite τ.range) {D : Form Y} (hD : D.Valid)
      (hn : ∀ γ, D.MapsTo D (τ γ))
      {i : X → Y} (hi : WMap i) {r : ℝ} (hr : 0 ≤ r)
      (hd : ∀ x y, dist (i x) (i y) = r * dist x y)
      {f : T → X} (hf : Ω.Regular f) (he : Equivariant ρ f) (ho : Equivariant τ (i ∘ f)) :
    Ω.J D (i ∘ f) = r ^ 2 * Ω.J B f

universe u v

theorem Plate.of_prerequisites [ClosedRealization.{u,v}] [ScalePricing.{u,v}] [FieldRecovery.SurfaceCosts.{v}] :
    Plate.{u,v} where
  scale := by
    intro T S _ _ p Ω X _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ ρ hρ B hB hm τ hτ D hD hn i hi r hr hd
      f hf he ho
    let N := ρ.ker ⊓ τ.ker
    have h : Ω.Cue N ρ f := ⟨inf_le_left, he, hf⟩
    have hi' : LipschitzWith ⟨r, hr⟩ i := .of_dist_le_mul fun x y => (hd x y).le
    have h' : Ω.Cue N τ (i ∘ f) := ⟨inf_le_right, ho, hf.post hi'⟩
    obtain ⟨s,F,inReel,post⟩ := ClosedRealization.one.{u,v} Ω N h
    have fin := inReel h hB hm
    have out := post i hi' h' hD hn
    refine fin.scale out (sq_nonneg r) (fun n => ?_)
    rcases hr.eq_or_lt with eq|pos
    · subst r
      obtain ⟨x⟩ := ‹Nonempty X›
      have hc : i ∘ F n = fun _ => i x := by
        funext y
        exact dist_eq_zero.mp ((hd ..).trans (zero_mul _))
      rw [hc, divided, FieldRecovery.SurfaceCosts.temper.const]
      simp
    · exact ((ScalePricing.scale i hi pos hd s.C s.d).field (fin.hold n)).2

theorem _root_.OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Pearl.of_prerequisites [Plate.{u,v}] :
    Pearl.{u,v} where
  similarity := by
    intro S _ _ _ _ _ T _ _ _ g p X _ _ _ _ _ _ Y _ _ _ _ _ _ B D ρ τ hc hB hD hm hn hρ hτ
      f hf i hi r hr hd he
    have := hc.reg.connected
    have : Nonempty X := (inferInstance : Nonempty T).map f
    have : Nonempty Y := (inferInstance : Nonempty X).map i
    exact Plate.scale (.shore g hc) (ρ := ρ) (τ := τ)
      hρ.to_subtype hB hm hτ.to_subtype hD hn hi hr hd hf.span hf.eqv he

variable
  {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
  {Ω : Expo p} {ρ : deck p →* (X ≃ᵢ X)} {f : T → X}

lemma invariant [MeshCosts.Tablet.{u}] {Γ : Type*} [Group Γ]
    (r : Γ →* (X ≃ᵢ X)) (h : Finite r.range) (hm : ∀ γ, WMap (r γ)) :
    ∃ B : Form X, B.Valid ∧ ∀ γ, B.MapsTo B (r γ) := by
  obtain ⟨D,hD⟩ := (MeshCosts.Tablet.wax X).get
  have ok : ∀ g : r.range, WMap g.val := by rintro ⟨_,γ,rfl⟩; exact hm _
  obtain ⟨hb,hb'⟩ := (MeshCosts.Tablet.wax X).average hD r.range ok
  exact ⟨_, hb, fun γ => hb' (r.rangeRestrict γ)⟩

-- The identity preserves centers; many similar one-liners (e.g. in FieldRecovery.Score).
private lemma idok {Z : Type*} [MetricSpace Z] [WSpace Z] : WMap (id : Z → Z) :=
  ⟨continuous_id, fun _ _ h => congrArg wCenter (ContinuousMap.ext h)⟩

namespace Tame

omit [Space X] [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] in
lemma const (Ω : Expo p) (x : X) : Ω.Tame 1 (fun _ => x) :=
  ⟨by rw [MonoidHom.range_one]; infer_instance, fun _ => idok, fun _ _ => rfl,
    Regular.const Ω x⟩

lemma primitive [MeshCosts.Tablet.{u}] (hf : Ω.Tame ρ f) :
    ∃ B : Form X, B.Valid ∧ ∀ γ, B.MapsTo B (ρ γ) :=
  invariant _ hf.finite hf.maps

lemma cash_eq [Plate.{u,u}] (hf : Ω.Tame ρ f)
    {B : Form X} (hB : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ)) : Ω.cash f = Ω.J B f := by
  let P : ℝ → Prop := fun c =>
    ∃ τ, ∃ D : Form X, Ω.Tame τ f ∧ D.Valid ∧ (∀ γ, D.MapsTo D (τ γ)) ∧ Ω.J D f = c
  have : P (Ω.cash f) :=
    Classical.epsilon_spec (p := P) ⟨_,ρ,B,hf,hB,hm,rfl⟩
  obtain ⟨τ,D,hg,hD,hn,h⟩ := this
  rw [← h]
  simpa using Plate.scale Ω hf.finite hB hm hg.finite hD hn
    idok zero_le_one (by simp) hf.span hf.eqv hg.eqv

omit [Space X] [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] in
lemma cue (hf : Ω.Tame ρ f) {N : Subgroup (deck p)} (h : N ≤ ρ.ker) :
    Ω.Cue N ρ f :=
  ⟨h,hf.eqv,hf.span⟩

variable [MeshCosts.Tablet.{u}] [Plate.{u,u}]

lemma shot (hf : Ω.Tame ρ f) {N : Subgroup (deck p)}
    {s : SetUp} {F : ℕ → s.C → X} (hF : Reel Ω N s f F)
    (h : N ≤ ρ.ker) :
    Shot s F (Ω.cash f) := by
  obtain ⟨B,hB,hm⟩ := hf.primitive
  rw [hf.cash_eq hB hm]
  exact hF (hf.cue h) hB hm

variable
  {Y : Type u} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
  [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
  {τ : deck p →* (Y ≃ᵢ Y)}

lemma cash_scale (hf : Ω.Tame ρ f)
    {i : X → Y} (hi : WMap i) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ x y, dist (i x) (i y) = r * dist x y)
    (hg : Ω.Tame τ (i ∘ f)) : Ω.cash (i ∘ f) = r ^ 2 * Ω.cash f := by
  obtain ⟨B,hB,hm⟩ := hf.primitive
  obtain ⟨D,hD,hn⟩ := hg.primitive
  rw [hf.cash_eq hB hm, hg.cash_eq hD hn]
  exact Plate.scale Ω hf.finite hB hm hg.finite hD hn hi hr hd hf.span hf.eqv hg.eqv

lemma cash_iso (hf : Ω.Tame ρ f)
    {i : X → Y} (hi : WMap i) (hd : Isometry i)
    (hg : Ω.Tame τ (i ∘ f)) : Ω.cash (i ∘ f) = Ω.cash f := by
  simpa using hf.cash_scale hi zero_le_one (fun x y => by rw [hd.dist_eq, one_mul]) hg

lemma cash_const (Ω : Expo p) (x : X) : Ω.cash (fun _ => x) = 0 := by
  have w : WMap (fun _ : X => x) := by
    refine ⟨continuous_const, fun _ v h => ?_⟩
    rw [← show ContinuousMap.const Circle x = v from ContinuousMap.ext h, wCenter_const]
  simpa [Function.comp_def] using (const Ω x).cash_scale w (le_refl 0) (by simp) (const Ω x)

variable [ClosedRealization.{u,u}]

lemma cash_drop (hf : Ω.Tame ρ f) {i : X → Y} {k : ℝ≥0} (hi : LipschitzWith k i)
    (h : ∀ s : SetUp, Invoice.Drop s.C s.d i)
    (hg : Ω.Tame τ (i ∘ f)) : Ω.cash (i ∘ f) ≤ Ω.cash f := by
  have := hf.finite
  have := hg.finite
  obtain ⟨s,F,hF,post⟩ := ClosedRealization.one.{u,u} Ω (ρ.ker ⊓ τ.ker) (hf.cue inf_le_left)
  have fin := hf.shot hF inf_le_left
  have out := hg.shot (post i hi) inf_le_right
  exact fin.drop out fun n => ((h s).field (fin.hold n)).2

variable
  {Z : Type u} [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
  [WSpace Z] [Space Z] [DiskSpace Z] [PureSpace Z]
  {μ : deck p →* (Z ≃ᵢ Z)}

lemma cash_split (hf : Ω.Tame ρ f)
    {i : X → Y} {j : X → Z} {k l : ℝ≥0}
    (hi : LipschitzWith k i) (hj : LipschitzWith l j)
    (h : ∀ s : SetUp, Invoice.Split s.C s.d i j)
    (hg : Ω.Tame τ (i ∘ f)) (hh : Ω.Tame μ (j ∘ f)) :
    Ω.cash (i ∘ f) + Ω.cash (j ∘ f) ≤ Ω.cash f := by
  have := hf.finite
  have := hg.finite
  have := hh.finite
  obtain ⟨s,F,hF,post⟩ :=
    ClosedRealization.one.{u,u} Ω (ρ.ker ⊓ (τ.ker ⊓ μ.ker)) (hf.cue inf_le_left)
  have fin := hf.shot hF inf_le_left
  have left := hg.shot (post i hi) (inf_le_right.trans inf_le_left)
  have right := hh.shot (post j hj) (inf_le_right.trans inf_le_right)
  exact fin.split left right fun n => ((h s).field (fin.hold n)).2.2

lemma cash_pair [PairPricing.{u,u,u}] {g : T → Y}
    (hf : Ω.Tame ρ f) (hg : Ω.Tame τ g)
    {i : X → Y → Z} (hi : WMap₂ i)
    (hd : ∀ a b x y, dist (i a x) (i b y) ^ 2 = dist a b ^ 2 + dist x y ^ 2)
    (hh : Ω.Tame μ (fun x => i (f x) (g x))) :
    Ω.cash (fun x => i (f x) (g x)) = Ω.cash f + Ω.cash g := by
  have := hf.finite
  have := hg.finite
  have := hh.finite
  obtain ⟨s,F,G,hF,hG,post⟩ :=
    ClosedRealization.shared.{u,u} Ω ((ρ.ker ⊓ τ.ker) ⊓ μ.ker)
      (hf.cue (inf_le_left.trans inf_le_left))
      (hg.cue (inf_le_left.trans inf_le_right))
  have left := hf.shot hF (inf_le_left.trans inf_le_left)
  have right := hg.shot hG (inf_le_left.trans inf_le_right)
  have out := hh.shot (post i (FieldRecovery.pair_lip hd)) inf_le_right
  exact left.pair right out fun n =>
    ((PairPricing.pair i hi hd s.C s.d).field (left.hold n) (right.hold n)).2

end Tame

theorem DilationPricing.of_prerequisites [Plate.{1,1}] [MeshCosts.Tablet.{1}] :
    DilationPricing where
  cash_scale := by
    intro _ _ _ _ _ Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i hi _ hr hd _ _ _ hf hg
    exact hf.cash_scale hi hr.le hd hg

end OAI.NumberTheory.Transcendence.PeriodBounds.Expo
