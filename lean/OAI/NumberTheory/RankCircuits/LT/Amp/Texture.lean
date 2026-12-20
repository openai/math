module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Finite
public import OAI.NumberTheory.RankCircuits.LT.Amp.Measure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

open Amp MeasureTheory

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

private lemma amp_norm_mass [SecondCountableTopology H] {A : Amp H} {s}
    (a : A.Smooth) (w : A.Within s) (h : A.mass ≠ 0) :
    ∃ B : Amp H, B.Smooth ∧ B.Within s ∧ B.mass = 1 :=
  ⟨_,a.smul A.mass⁻¹,w.smul _,by rw [mass_smul, inv_mul_cancel₀ h]⟩

lemma Amp.exists_smooth [SecondCountableTopology H] {x : H} {s : Set H} (hs : s ∈ 𝓝 x) :
    ∃ A : Amp H, A.Smooth ∧ A.Within s ∧ A.mass = 1 := by
  obtain ⟨f,ef,z,k,h⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) (isOpen_interior (s := s)).isClosed_compl
    (by simpa using mem_interior_iff_mem_nhds.mpr hs)
  have nz : f x ≠ 0 := by rw [ef (Set.mem_singleton x)]; simp
  have p : 0 < ∫ y, f y ∂(Measure.haar) :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero k (fun y => (h y).1) nz
  let φ := Complex.ofReal ∘ f
  have kφ : HasCompactSupport (Complex.ofReal ∘ f) := k.comp_left Complex.ofReal_zero
  let A := test φ
  have d : A.Has φ := has_test (by unfold φ; fun_prop) kφ
  have w : A.Within s := d.within.mono (by
    intro y hy
    by_contra hn
    exact hy (by simp [φ,z (show y ∉ interior s from fun e => hn (interior_subset e))]))
  apply amp_norm_mass (Has.smooth d) w
  rw [d.mass]
  simp only [φ, Function.comp_def]
  rw [integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr p.ne'

lemma Amp.smooth_one [SecondCountableTopology H] [DiscreteTopology H] :
    (1 : Amp H).Smooth := by
  rw [← Amp.sub_bot_eq]
  exact smooth_subgroup (isOpen_discrete _)

namespace Bank
variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}
variable [T2Space G]


lemma zone_closed (s) : IsClosed (b.zone s : Set G) := by
  have : (b.zone s : Set G) = {x | b.clip s x = x} :=
    Set.ext fun x => ⟨b.clip_of_mem,fun (e : _ = _) => e ▸ b.clip_mem s x⟩
  rw [this]
  exact isClosed_eq (b.continuous_clip s) continuous_id

lemma localZoneLCS [LocallyCompactSpace G] (s) :
    LocallyCompactSpace (b.zone s) :=
  (b.zone_closed s).locallyCompactSpace

end Bank

private local instance ampSubSecond {G : Type} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (S : Subgroup G) : SecondCountableTopology S :=
  inferInstanceAs (SecondCountableTopology (S : Set G))

attribute [scoped instance] Bank.localZoneLCS

namespace Bank
variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

set_option linter.unusedSectionVars false

variable [T2Space G]
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A smooth Amp on the zone, pushed to the ambient group. -/
def Texture (s : Set ι) (A : Amp G) :=
  ∃ U : Amp (b.zone s), U.Smooth ∧ U.push (b.zone s).subtype = A

variable {b} {A B : Amp G}

lemma Texture.within (h : b.Texture s A) : A.Within (b.zone s) := by
  obtain ⟨U,_,rfl⟩ := h
  exact ((within_univ U).push _).mono (by rintro _ ⟨x,_,rfl⟩; exact x.property)

lemma Texture.smooth (h : b.Texture Set.univ A) : A.Smooth := by
  obtain ⟨U,u,rfl⟩ := h
  exact u.push_open (show IsOpenEmbedding ((b.zone Set.univ).subtype) from
    IsOpen.isOpenEmbedding_subtypeVal (by simp))

lemma texture_singleton (b : Bank G X) (i) [IsTopologicalGroup (X i)]
    [T2Space (X i)] [LocallyCompactSpace (X i)] [SecondCountableTopology (X i)]
    [MeasurableSpace (X i)] [BorelSpace (X i)]
    {D : Amp (X i)} (d : D.Smooth) : b.Texture {i} (D.push (b.send i)) :=
  ⟨_,d.push_equiv (b.localZone i).symm,
    push_push D (b.localZone i).symm.toHomeomorph.continuous continuous_subtype_val⟩

lemma texture_empty (b : Bank G X) : b.Texture ∅ 1 := by
  have : DiscreteTopology (b.zone ∅) := by rw [b.zone_empty]; infer_instance
  exact ⟨1, smooth_one, push_one continuous_subtype_val⟩

lemma Texture.mul (h : b.Texture s A) (h' : b.Texture t B) (d : Disjoint s t) :
    b.Texture (s ∪ t) (A * B) := by
  obtain ⟨U,u,rfl⟩ := h
  obtain ⟨V,v,rfl⟩ := h'
  refine ⟨_,(u.prod v).push_equiv (b.splitZone d).symm,?_⟩
  have cs : Continuous (b.zone s).subtype := continuous_subtype_val
  have ct : Continuous (b.zone t).subtype := continuous_subtype_val
  rw [mul_def, prod_push U V cs ct, push_push _ (by fun_prop) continuous_mul,
    push_push _ (map_continuous _) (show Continuous (b.zone (s ∪ t)).subtype
      from continuous_subtype_val)]
  rfl

lemma texture_noncommProd {α : Type*} (T : Finset α) (g : α → ι) (inj : Function.Injective g)
    (D : α → Amp G) (h : ∀ a ∈ T, b.Texture {g a} (D a))
    (c : (T : Set α).Pairwise (Function.onFun Commute D)) :
    b.Texture (g '' (T : Set α)) (T.noncommProd D c) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using b.texture_empty
  | @insert a T ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    rw [show g '' ((insert a T : Finset α) : Set α) = {g a} ∪ g '' (T : Set α) by simp [Set.image_insert_eq]]
    refine (h _ (Finset.mem_insert_self ..)).mul
      (ih (fun a' h' => h _ (Finset.mem_insert_of_mem h')) _) ?_
    simpa [inj.mem_set_image] using ha

lemma Texture.smooth_of_left
    [(Measure.haar : Measure G).IsMulRightInvariant]
    (h : b.Texture s A)
    (l : ∀ᶠ g in 𝓝 1, g ∈ b.zone sᶜ → point g * (A * B) = A * B) :
    (A * B).Smooth := by
  let p := (b.zone sᶜ).subtype
  have c : Continuous p := continuous_subtype_val
  have e : {g | point (p g) * (A * B) = A * B} ∈ 𝓝 1 := by
    have t := c.tendsto 1
    rw [map_one] at t
    exact (t.eventually l).mono (fun g h => h g.property)
  obtain ⟨V,v,w,m⟩ := exists_smooth e
  have r : V.push p * (A * B) = A * B := by
    rw [(w.push p).mul_of_point_mul (D := A * B), mass_push _ c, m, one_smul]
    rintro _ ⟨_,q,rfl⟩; exact q
  have h' : b.Texture sᶜ (V.push p) := ⟨V,v,rfl⟩
  have hv := h'.mul h disjoint_compl_left
  rw [Set.compl_union_self] at hv
  rw [← r, ← mul_assoc]
  exact hv.smooth.mul_right B

end Bank
end OAI.NumberTheory.RankCircuits.LT
