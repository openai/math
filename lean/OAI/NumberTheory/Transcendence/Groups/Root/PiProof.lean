module

public import OAI.NumberTheory.Transcendence.Groups.Root.PiSpec
public import OAI.NumberTheory.Transcendence.Groups.Root.Separation
import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Fields.TopAuto

/-!
# Naturality for the algebraic fundamental group
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Root

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G L T : Subgroup (GL n ℂ)}


namespace Frame

variable (F : Frame G)
section split

variable [TorusTheory] (hq : DefinedOver ℚ (SetLike.coe G))

lemma conj_p {ν : ℂˣ → G} (h : IsCochar G (fun t => (ν t).val)) (l : F.L) :
    ∃ g ∈ G, ∀ t, g * (ν t).val * g⁻¹ = (l * F.p (ν t) * l⁻¹).val := by
  have ht := IsTorus.range_cochar _ h.regular_hom
  obtain ⟨u,hu,hc⟩ := F.closed.theory.conj_into_levi F.levi ht.closed
    (by rintro _ ⟨t,rfl⟩; exact h.mem t) ht.reductive
  let v : G := ⟨u,unipotentRadical_le G hu⟩
  have he : F.p v = 1 := (F.levi.proj_eq_one_iff F.closed v).mpr hu
  refine ⟨l.val * v.val, mul_mem (F.levi.le l.prop) v.prop, fun t => ?_⟩
  have e : (F.p (v * ν t * v⁻¹)).val = _ :=
    F.p_self (hc _ ⟨t,rfl⟩)
  rw [map_mul,map_mul,map_inv,he,inv_one,mul_one,one_mul] at e
  simp [e,v,mul_assoc]; rfl

include hq

lemma rational_p (hl : DefinedOver ℚ (SetLike.coe F.L)) :
    RationalOn ℚ (fun g => (F.p g).val) := by
  intro σ hσ g hg hg'
  let y := F.p ⟨g,hg⟩
  have he := F.closed.theory.radical_definedOver hq σ hσ
    ((F.levi.proj_eq_iff F.closed ⟨g,hg⟩ y).mp rfl)
  rw [twist_mul,twist_inv] at he
  exact congrArg Subtype.val ((F.levi.proj_eq_iff F.closed ⟨_,hg'⟩
    ⟨_,hl σ hσ y.prop⟩).mpr he).symm

lemma splitModel (hl : DefinedOver ℚ (SetLike.coe F.L))
    (hc : ∀ ν, IsCochar F.T ν → EquivariantOver qbar ν) :
    F.SplitModel where
  levi := hl
  torus σ hσ x hx := by
    have : F.T ≤ twist σ.symm F.T :=
      torus_le_of_cochars (F.torus.closed.twist_subgroup _) F.torus.toIsTorus
        (fun ν h hr t => mem_twist_subgroup.mpr (by
          change twist σ (ν t) ∈ _
          rw [hc ν (.of_hom ν h hr) σ hσ]; exact hr _))
    exact mem_twist_subgroup.mp (this hx)
  cochar := hc _
  projection := by
    refine ⟨F.p,F.regular_p,F.rational_p hq hl,F.levi.proj_inclusion F.closed,
      F.levi.proj_eq_one_iff F.closed,?_⟩
    intro ν h l ν' ht
    obtain ⟨g,hg,he⟩ := F.conj_p h l
    refine ⟨_,congrArg cocharDeriv (funext he),
      F.class_of_conj h hg (fun t => he t ▸ ht t)⟩

lemma exists_splitModel (hG : ZClosed (SetLike.coe G))
    (hc : ZConnected (SetLike.coe G)) : ∃ F : Frame G, F.SplitModel := by
  obtain ⟨L,hl,hd⟩ := hG.theory.exists_levi hq
  obtain ⟨T,ht,h⟩ := exists_maxTorus_descent hl.closed (hd.of_rat qbar)
  refine ⟨⟨L,T,hG,hc,hl,ht⟩, splitModel _ hq hd ?_⟩
  intro ν hν
  exact h hν.hom hν.regular_hom hν.mem

end split

variable [Separation]

lemma change_frame (E : Frame G) :
    ∃ e : F.PiOne ≃+ E.PiOne, ∀ ν x, F.IsClass ν x → E.IsClass ν (e x) := by
  have hi : Isogeny (MonoidHom.id G) :=
    ⟨F.closed,F.connected,regular_id,surjective_id, by
      rw [(MonoidHom.ker_eq_bot_iff (MonoidHom.id G)).mpr injective_id]; infer_instance⟩
  obtain ⟨f,hf⟩ := E.pi_map hi F
  have hh ν x (h : F.IsClass ν x) : E.IsClass ν (f x) := hf h.1.restrict x h
  refine ⟨.ofBijective f ⟨?_,?_⟩,hh⟩
  · rw [injective_iff_map_eq_zero f]
    intro x hx
    obtain ⟨ν,h⟩ := F.class_surjective x
    exact E.pi_injective_aux hi F h.1.restrict _ h (hx ▸ hh _ _ h)
  · intro y
    obtain ⟨ν,h⟩ := E.class_surjective y
    obtain ⟨x,hx⟩ := F.exists_class h.1
    exact ⟨x,E.class_unique (hh _ _ hx) h⟩

variable {m : Type} [Fintype m] [DecidableEq m] {H : Subgroup (GL m ℂ)}
variable {p : H →* G} {E : Frame H} {f : E.PiOne →+ F.PiOne}

lemma isogeny_result (hp : Isogeny p) (hf : F.IsPiMap p E f) :
      Injective f ∧
      Nonempty (Multiplicative (F.PiOne ⧸ f.range) ≃* p.ker) ∧
      ∀ ν x, F.IsClass ν x → (Lifts p ν ↔ x ∈ f.range) := by
  obtain ⟨c,hs,hc⟩ := F.crossing hp
  have he : f.range = c.ker := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      obtain ⟨ν,h⟩ := E.class_surjective y
      exact (hc _ _ (hf h.1.restrict _ h)).mpr
        ⟨_,h.1.regular_restrict,fun _ => rfl⟩
    · intro x hx
      obtain ⟨ν,h⟩ := F.class_surjective x
      obtain ⟨τ,hτ,he⟩ := (hc _ _ h).mp hx
      obtain ⟨y,hy⟩ := E.exists_class (IsCochar.of_cod τ hτ)
      rw [← funext he] at h
      exact ⟨y,F.class_unique (hf _ _ hy) h⟩
  rw [he]
  refine ⟨?_, ⟨(QuotientAddGroup.quotientKerEquivOfSurjective c hs).toMultiplicative⟩,
    fun _ _ h => (hc _ _ h).symm⟩
  rw [injective_iff_map_eq_zero f]
  intro y hy
  obtain ⟨ν,h⟩ := E.class_surjective y
  exact F.pi_injective_aux hp E h.1.restrict y h (hy ▸ hf _ _ h)

lemma properties : F.Properties where
  change := F.change_frame
  conjugate h _ hg := h.conj hg
  galois hG := by
    have he (σ : Gal(qbar/ℚ)) : ∃ τ : GalC, ∀ z : qbar, τ z.val = (σ z).val := by
      obtain ⟨τ,h⟩ := Fields.exists_extend_qbar σ
      exact ⟨τ.toRingEquiv,h⟩
    refine ⟨he,?_⟩
    choose ext hx using he
    choose a ha using fun σ => F.canonical.twist hG (ext σ)
    have hf (σ : Gal(qbar/ℚ)) (τ : GalC) (hτ : ∀ z : qbar, τ z.val = (σ z).val)
        ν x (h : F.IsClass ν x) : F.IsClass (twisted τ ν) (a σ x) :=
      ((F.descent hG h.1 (ext σ) τ (fun z hz =>
        (hx _ _).trans (hτ ⟨z,mem_algebraicClosure_iff.mpr hz⟩).symm)).2 _).mp (ha σ _ _ h)
    let action : Gal(qbar/ℚ) →* AddMonoid.End F.PiOne := {
      toFun := a
      map_one' := by
        ext x
        obtain ⟨ν,h⟩ := F.class_surjective x
        have hc := hf 1 (.refl ℂ) (fun _ => rfl) _ _ h
        rw [show twisted (.refl ℂ) ν = ν from funext (by simp [twisted])] at hc
        exact F.class_unique hc h
      map_mul' σ σ' := by
        ext x
        obtain ⟨ν,h⟩ := F.class_surjective x
        have hc := hf (σ*σ') ((ext σ').trans (ext σ)) (by simp [hx]) _ _ h
        have eq : twisted ((ext σ').trans (ext σ)) ν =
            twisted (ext σ) (twisted (ext σ') ν) := by
          funext t
          rw [twisted,twist_trans,twisted,twisted]
          rw [show ((ext σ').trans (ext σ)).symm = (ext σ).symm.trans (ext σ').symm by rfl,
            twist_trans]
        rw [eq] at hc
        exact F.class_unique hc (ha σ _ _ (ha σ' _ _ h))
    }
    refine ⟨action,hf,?_⟩
    intro ν x h
    unfold dGroup
    congr 1
    apply Set.Subset.antisymm
    · rintro y ⟨τ,h'⟩
      let σ : Gal(ℂ/ℚ) := {
        τ with commutes' := Fixes.rat _
      }
      exact ⟨galRes σ, F.class_unique
        (hf _ τ (fun z => (coe_galRes σ z).symm) _ _ h) h'⟩
    · rintro _ ⟨σ,rfl⟩
      exact ⟨_,ha σ _ _ h⟩
  splitModel hq := exists_splitModel hq F.closed F.connected
  isogeny hp E := by
    obtain ⟨f,hf⟩ := F.pi_map hp E
    refine ⟨⟨f,hf,?_⟩,fun _ => F.isogeny_result hp⟩
    intro g hg
    ext x
    obtain ⟨ν,h⟩ := E.class_surjective x
    exact F.class_unique (hg h.1.restrict _ h) (hf _ _ h)

end Frame

theorem PiTheory.assemblyStep [Separation] : PiTheory where
  toRootBridge := RootBridge.assemblyStep
  properties F := F.properties

end OAI.NumberTheory.Transcendence.Groups.Root
