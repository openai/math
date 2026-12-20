module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Curtain
public import OAI.NumberTheory.RankCircuits.LT.Geo.Zone

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

omit [TopologicalSpace G] in
private theorem sum_compare {Γ Δ : Type} [Group Γ] (V : Subgroup G)
    (w : Γ →* G) (j : Δ → Γ) (inj : Function.Injective j)
    (range : ∀ γ, w γ ∈ V ↔ ∃ d, j d = γ)
    {b f : G → ℂ} (sb : Function.support b ⊆ (V : Set G))
    (per : ∀ γ x, f (w γ * x) = f x)
    (cover : ∀ x, f x ≠ 0 → ∃ γ, w γ * x ∈ V)
    (small : ∀ x ∈ V, HasSum (fun d => b (w (j d) * x)) (f x)) (x) :
    HasSum (fun γ => b (w γ * x)) (f x) := by
  by_cases h : ∃ γ, w γ * x ∈ V
  · obtain ⟨γ,hx⟩ := h
    rw [← per γ x]
    apply (Equiv.mulRight γ).hasSum_iff.mp
    simp only [Function.comp_def, Equiv.coe_mulRight, map_mul,mul_assoc]
    exact (inj.hasSum_iff fun y hn => not_not.mp fun hy =>
      hn ((range y).mp ((V.mul_mem_cancel_right hx).mp (sb hy)))).mp (small _ hx)
  · have z : f x = 0 := not_not.mp (mt (cover x) h)
    have bz (γ) : b (w γ * x) = 0 := not_not.mp fun hb => h ⟨γ,sb hb⟩
    simp [bz,z]

variable {L P Γ Δ : Type} [CommGroup L] [TopologicalSpace L]
    [TopologicalSpace P] [T2Space P] [Group Γ] [Group Δ]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [T2Space G]

variable [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

theorem Zone.density
    {V : Subgroup G} {π : G →* H} (z : Zone V π)
    {μ : Measure G} [μ.IsHaarMeasure] (ν : Measure L) [ν.IsHaarMeasure]
    {χ : H → P} {o : H → H} {i : L →* H} {r : L → P}
    (rib : Ribbon (projMeasure V π μ) χ o i r 1)
    {w : Γ →* G} (thin : Thin w)
    (j : Δ → Γ) (inj : Function.Injective j)
    (range : ∀ γ, w γ ∈ V ↔ ∃ d, j d = γ)
    {ℓ : Δ →* L} (lat : ∀ d, π (w (j d)) = i (ℓ d))
    {O : G → G} (stab : ∀ γ x, O (w γ * x) = O x)
    (moves : ∀ x ∈ V, O x ∈ V)
    (proj : ∀ x, π (O x) = o (π x))
    (f : C_c(G, ℂ)) (level : ∀ a ∈ V, π a = 1 → ∀ x, f (x*a) = f x)
    (sf : Function.support f ⊆ (V : Set G))
    {C K : Set G} (k : IsCompact K) (sub : K ⊆ (V : Set G))
    (cover : ∀ x, O x ∈ C → ∃ γ, w γ * x ∈ K)
    (supp : Function.support f ⊆ C)
    (near : ∀ y ∈ V, π y = o 1 → y ∈ C) :
    (∃ b, Curtain ℓ b) ∧
    ∀ b, Curtain ℓ b → ∃ g : C_c(G, ℂ), (∀ x, HasSum (fun γ => g (w γ * x)) (f (O x))) ∧
      Radial ν r (fun p => (∫ y, b y ∂ν) * ∫ x, f x * p (χ (π x)) ∂μ) (∫ x, g x ∂μ) := by
  have jv (d) : w (j d) ∈ V := (range _).mpr ⟨d,rfl⟩
  constructor
  · have th : Thin ℓ := by
      intro S hS
      refine ((thin (z.precompact (hS.image rib.inc_cont))).preimage inj.injOn).subset ?_
      intro d hd
      exact ⟨jv d,_,hd,(lat d).symm⟩
    refine th.curtain (rib.compact_preimage (k.image z.cont)) fun t => ?_
    obtain ⟨x,xv,e⟩ := z.surj (i t)
    obtain ⟨γ,hγ⟩ := cover x (near _ (moves _ xv) (by simpa [proj,e] using rib.act t 1))
    obtain ⟨d,rfl⟩ := (range γ).mp ((V.mul_mem_cancel_right xv).mp (sub hγ))
    exact ⟨d, _, hγ, by rw [map_mul,e,lat,map_mul]⟩
  intro b hb
  have := z.haar μ
  obtain ⟨F,ef⟩ := z.descend f level
  obtain ⟨g',hs,dens⟩ := rib.density ν hb F
  obtain ⟨g,sg,eg⟩ := z.lift g'
  refine ⟨g, sum_compare V w j inj range (f := f ∘ O) sg (fun γ x => congrArg f (stab γ x))
    (fun x hx => (cover x (supp hx)).imp fun _ h => sub h) ?_, ?_⟩
  · intro x xv
    simp only [Function.comp_apply, ef _ (moves x xv),proj]
    have e (d) : g (w (j d) * x) = g' (i (ℓ d) * π x) := by
      rw [eg _ (V.mul_mem (jv d) xv), map_mul, lat]
    simp_rw [e]
    exact hs _
  · rw [z.integral μ sg g'.continuous eg]
    refine dens.congr fun p pc => ?_
    exact congrArg (_ * ·) (z.integral μ
      (g := fun x => f x * p (χ (π x))) (fun _ h => sf (left_ne_zero_of_mul h))
      (F.continuous.mul (pc.comp rib.cast_cont)) (fun x xv => by rw [ef _ xv]; rfl)).symm

end OAI.NumberTheory.RankCircuits.LT.Geo
