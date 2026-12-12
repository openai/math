module

import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Split
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Closed
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DilationCost

/-!
# Finite monodromy on the wires

Cost rules and application to splitting and grading.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Expo
open scoped NNReal Alphabet

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
    {Ω : Expo p}

namespace Arena

section Action
variable [Digit]
  {X : Type} {Γ : Type} [Group Γ]

def transport (A : Arena) (X : Type) : Equiv.Perm X →* (A X ≃ᵢ A X) where
  toFun e := {
    toFun := run e
    invFun := run (invG e)
    left_inv := run_inv _
    right_inv := run_inv' _
    isometry_toFun := isometry_run _
  }
  map_one' := IsometryEquiv.ext (fun x => run_id x)
  map_mul' g h := IsometryEquiv.ext (fun x => run_seq (A := X) (B := X) (C := X) h g x)

public lemma mono_apply (A : Arena) (ρ : Γ →* Equiv.Perm X) :
    ∀ γ x, A.monodromy ρ γ x = run (ρ γ) x :=
  Classical.epsilon_spec
    (p := fun τ : Γ →* (A X ≃ᵢ A X) => ∀ γ x, τ γ x = run (ρ γ) x)
    ⟨(transport A X).comp ρ, fun _ _ => rfl⟩

public lemma mono_finite (A : Arena) [Finite X] (ρ : Γ →* Equiv.Perm X) :
    Finite (A.monodromy ρ).range := by
  have e : A.monodromy ρ = (transport A X).comp ρ := by ext γ x; exact mono_apply ..
  rw [e, MonoidHom.range_comp]
  exact ((Set.toFinite (ρ.range : Set (Equiv.Perm X))).image (transport A X)).to_subtype

public lemma mono_wMap (A : Arena) (ρ : Γ →* Equiv.Perm X) (γ : Γ) :
    WMap (A.monodromy ρ γ) := by
  rw [funext (A.mono_apply ρ γ)]
  exact PreservesInterpolation.wMap_run _

public lemma IsTariff.monodromy {A : Arena} {B : Form (A X)}
    (h : IsTariff B) (ρ : Γ →* Equiv.Perm X) (γ : Γ) :
    B.MapsTo B (A.monodromy ρ γ) := by
  rw [funext (A.mono_apply ρ γ)]
  exact h.symmetry _

public lemma Hosts.tame {A : Arena} [Alphabet X] {ρ} {f : T → A X}
    (hf : A.Hosts Ω ρ f) :
    Ω.Tame (A.monodromy ρ) f :=
  ⟨A.mono_finite ρ, A.mono_wMap ρ,
    fun γ x => (hf.eqv γ x).trans (A.mono_apply _ _ _).symm, hf.span⟩

lemma tariff_result [MeshCosts.Tablet.{1}] (A : Arena) [A.Spry] (X : Type) [Alphabet X] :
    IsTariff (A.tariff X) := by
  obtain ⟨B,hB,h⟩ := invariant (transport A X)
    ((Set.finite_range (transport A X)).to_subtype) (fun γ => PreservesInterpolation.wMap_run _)
  let : Nonempty (Form (A X)) := ⟨B⟩
  exact Classical.epsilon_spec (p := IsTariff) ⟨B,hB,h⟩

end Action

end Arena

public theorem ArenaPricing.of_prerequisites [MeshCosts.Tablet.{1}] [Plate.{1,1}] :
    ArenaPricing where
  monodromy A := by intros; exact Arena.mono_apply ..
  tariff := by intros; exact Arena.tariff_result ..
  via_cash := by
    intro _ A _ _ _ _ _ _ _ X _ ρ f hf
    have h := Arena.tariff_result A X
    exact ⟨hf.tame, (hf.tame.cash_eq h.valid (h.monodromy ρ)).symm⟩
  induced {Γ} _ {X Q K} _ _ _ e he ρ ha hs := by
    let f γ := AddMonoidHom.mk' (ρ γ) (ha γ)
    have quot (γ) : Function.FactorsThrough (he.proj ∘ f γ) he.proj := by
      intro x y hy
      rw [Function.comp_apply, Function.comp_apply, ← sub_eq_zero, ← map_sub, ← map_sub]
      exact hs _ _ (by rw [map_sub,hy,sub_self])
    choose q hq using fun γ => (Function.factorsThrough_iff _).mp (quot γ)
    choose k hk using fun γ x => (he.exact (ρ γ (he.incl x))).mp
      (hs _ _ ((he.exact _).mpr ⟨x,rfl⟩))
    let := MulAction.compHom X ρ
    let : SMul Γ Q := ⟨q⟩
    let : SMul Γ K := ⟨k⟩
    let := he.surjective.mulAction he.proj (fun γ x => congrFun (hq γ) x)
    let := he.injective.mulAction he.incl hk
    exact ⟨MulAction.toPermHom .., MulAction.toPermHom ..,
      fun γ => congrFun (hq γ), fun γ k => (hk γ k).symm,
      fun γ => he.triangular he (f γ) _ _ (congrFun (hq γ)) (fun k => (hk γ k).symm)⟩

namespace Arena
variable [Digit] {A : Arena} {X Q K : Type}

public lemma Hosts.cash [ArenaPricing] [A.Spry] [Alphabet X] {ρ} {f : T → A X}
    (hf : A.Hosts Ω ρ f) : A.total Ω f = Ω.cash f :=
  (ArenaPricing.via_cash A Ω hf).2

namespace MenuProof

variable [Facts] [Alphabet Q] [Alphabet K]

lemma split_tame {ρ} {f : T → A (Q × K)} (hf : Ω.Tame ρ f)
    (hs : ∀ γ (a : A Q) (b : A K), ∃ c : A Q, ∃ d : A K, ρ γ (a ⊠ b) = c ⊠ d) :
    Ω.Tame ρ (fun x => splitState (f x)) := by
  refine ⟨hf.finite,hf.maps,?_,Regular.post hf.span short_split⟩
  intro γ x
  have forward δ : Set.MapsTo (ρ δ) Proof.products Proof.products := by
    rintro _ ⟨a,b,rfl⟩
    exact hs δ a b
  dsimp only
  rw [hf.eqv, Proof.split_part, Proof.split_part]
  exact Split.part_map _ (ρ γ).isometry (forward _) (fun y hy =>
    ⟨_, forward γ⁻¹ hy, by simp⟩) _

omit [Alphabet Q] [Alphabet K] in
lemma split_hosts {ρ} {f : T → A (Q × K)} (hf : A.Hosts Ω ρ f)
    {τ : deck p →* Equiv.Perm Q} {μ : deck p →* Equiv.Perm K}
    (hs : ∀ γ, ρ γ = Equiv.prodCongr (τ γ) (μ γ)) :
    A.Hosts Ω ρ (fun x => splitState (f x)) ∧
    A.Hosts Ω τ (fun x => splitQ (f x)) ∧ A.Hosts Ω μ (fun x => splitK (f x)) := by
  have eqv γ x : splitState (f (γ.val x)) = run (ρ γ) (splitState (f x)) := by
    rw [hf.eqv, hs, split_run]
  have h γ x := eqv γ x
  simp_rw [hs, splitState, Hush.run_prod, Proof.pack_eq] at h
  exact ⟨⟨eqv,Regular.post hf.span short_split⟩,
    ⟨fun γ x => (h γ x).1,Regular.post hf.span short_splitQ⟩,
    ⟨fun γ x => (h γ x).2,Regular.post hf.span short_splitK⟩⟩

variable [A.Spry] [ClosedRealization.{1,1}] [MeshCosts.Tablet.{1}] [Plate.{1,1}]
    [SurfaceCostRules]

lemma split_drop {ρ} {f : T → A (Q × K)}
    (hf : Ω.Tame ρ f)
    (hg : Ω.Tame ρ (fun x => splitState (f x))) :
    Ω.cash (fun x => splitState (f x)) ≤ Ω.cash f :=
  hf.cash_drop short_split (fun _ => ((SurfaceCostRules.tray ..).split Q K).1) hg

variable [Alphabet X]

lemma grades (e : X ≃ Q × K)
    {ρ} {f : T → A X} (hf : Ω.Tame ρ f)
    {τ μ} (hq : Ω.Tame τ (fun x => gradeQ e (f x)))
    (hk : Ω.Tame μ (fun x => gradeK e (f x))) :
    Ω.cash (fun x => gradeQ e (f x)) + Ω.cash (fun x => gradeK e (f x)) ≤ Ω.cash f :=
  hf.cash_split (short_gradeQ e) (short_gradeK e)
    (fun _ => ((SurfaceCostRules.tray ..).grade e).2) hq hk

variable [ArenaPricing]

lemma grade_hosts (e : X ≃ Q × K) {ρ} {f : T → A X} (hf : A.Hosts Ω ρ f)
    {τ : deck p →* Equiv.Perm Q} {μ : deck p →* Equiv.Perm K}
    (h : ∀ γ x,
      gradeQ e (run (ρ γ) (f x)) = run (τ γ) (gradeQ e (f x)) ∧
      gradeK e (run (ρ γ) (f x)) = run (μ γ) (gradeK e (f x))) :
    A.Hosts Ω τ (fun x => gradeQ e (f x)) ∧ A.Hosts Ω μ (fun x => gradeK e (f x)) ∧
    A.total Ω (fun x => gradeQ e (f x)) + A.total Ω (fun x => gradeK e (f x)) ≤ A.total Ω f := by
  simp_rw [← hf.eqv] at h
  refine (fun hq hk => ⟨hq,hk,?_⟩)
    ⟨fun γ x => (h γ x).1, Regular.post hf.span (short_gradeQ e)⟩
    ⟨fun γ x => (h γ x).2, Regular.post hf.span (short_gradeK e)⟩
  rw [hf.cash,hq.cash,hk.cash]
  exact grades e hf.tame hq.tame hk.tame

lemma menu [PairPricing.{1,1,1}] : A.Menu Ω where
  projection hf hs :=
    let hg := split_tame hf hs
    ⟨hg,split_drop hf hg⟩
  split hf _ _ hs := by
    obtain ⟨hg,hq,hk⟩ := split_hosts hf hs
    rw [hf.cash,hg.cash,hq.cash,hk.cash]
    exact ⟨hg,hq,hk,hf.tame.cash_split short_splitQ short_splitK
      (fun _ => ((SurfaceCostRules.tray ..).split ..).2) hq.tame hk.tame,
      split_drop hf.tame hg.tame⟩
  grading := by intros; apply grades <;> assumption
  grade e _ _ hf τ μ hs := by
    refine grade_hosts e hf (fun γ x => ?_)
    have h := hs γ
    exact ⟨gradeQ_run e e _ (τ γ) (μ γ) (by intros; rw [h, e.apply_symm_apply]) _,
      gradeK_run e e _ (τ γ) (μ γ) (by intros; rw [h, e.apply_symm_apply]) _⟩
  gradeFlag he _ _ hf hc τ μ hs := by
    refine grade_hosts _ hf (fun γ x => ?_)
    obtain ⟨_,h⟩ := hc x
    have ht := hs γ⁻¹
    rw [map_inv,map_inv,map_inv] at ht
    exact ⟨gradeQ_section he _ _ (τ γ) (μ γ) ht h, gradeK_section he _ _ (τ γ) (μ γ) ht h⟩
  tensor {Q K} _ _ {τ μ f g} hf hg := by
    let := MulAction.compHom Q τ
    let := MulAction.compHom K μ
    let ρ := MulAction.toPermHom (deck p) (Q × K)
    have eq γ : ρ γ = Equiv.prodCongr (τ γ) (μ γ) := by ext <;> rfl
    have hh : A.Hosts Ω ρ (fun x => f x ⊠ g x) := by
      refine ⟨fun γ x => ?_, Regular.post (Regular.pair hf.span hg.span)
        (FieldRecovery.pair_lip (p := fun x y => x ⊠ y) sq_pack)⟩
      rw [hf.eqv,hg.eqv,eq,Hush.run_prod]
    rw [hf.cash,hg.cash,hh.cash]
    exact ⟨⟨ρ,hh,eq⟩,hf.tame.cash_pair hg.tame PreservesInterpolation.wMap_pack sq_pack hh.tame⟩

end MenuProof
end Arena

public theorem CircuitInequalities.of_prerequisites [Arena.Facts] [ArenaPricing]
    [ClosedRealization.{1,1}] [MeshCosts.Tablet.{1}] [Plate.{1,1}] [SurfaceCostRules] [PairPricing.{1,1,1}] :
    CircuitInequalities where
  menu := by intros; exact Arena.MenuProof.menu
  packed := by
    intro _ A _ _ _ _ _ _ Ω X Q K _ _ _ e _ _ hf _ hg
    exact hf.cash_drop (Arena.short_grades e)
      (fun _ => ((SurfaceCostRules.tray ..).grade e).1) hg

end OAI.NumberTheory.Transcendence.PeriodBounds
