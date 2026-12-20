module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.CompactProducts
public import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hirsch
import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleHirsch


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.Compact

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.SFT (XHom)
open Function (Injective Surjective Bijective)
open Et (SchPair)

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

open Et Et.Hirsch EtaleHirsch

/-! ### Finite graded frames -/

section Frame

variable (F : Type) [Field F] (K : Cx.{1}) [K.Scalar F]

private def groupSlot (r : ℤ → Type) (i : ℤ) : r i ≃ {a : Sigma r // a.1 = i} where
  toFun x := ⟨⟨_,x⟩,rfl⟩
  invFun a := a.2 ▸ a.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨a,rfl⟩; rfl

private lemma frame (hf : ∀ i, Module.Finite F (K.H i))
    (hb : ∃ l u, ∀ i, i ∉ Set.Icc l u → Subsingleton (K.H i)) :
    ∃ (I : Type) (_ : Fintype I) (d : I → ℤ),
      Nonempty (∀ i, Module.Basis {a // d a = i} F (K.H i)) := by
  let r := fun i => Fin (Module.finrank F (K.H i))
  obtain ⟨l,u,h⟩ := hb
  have hd (a : Sigma r) : a.1 ∈ Set.Icc l u := by
    obtain ⟨i,a⟩ := a
    by_contra hi
    have := h i hi
    simpa only [Module.finrank_zero_of_subsingleton, Nat.not_lt_zero] using a.isLt
  have : Finite (Sigma r) :=
    .of_surjective (fun a : Σ i : Set.Icc l u, r i => (⟨_,a.2⟩ : Sigma r))
      (fun a => ⟨⟨⟨_,hd a⟩,a.2⟩,rfl⟩)
  exact ⟨_,Fintype.ofFinite _,Sigma.fst,
    ⟨fun i => (Module.finBasis F _).reindex (groupSlot r i)⟩⟩

variable {F K} {I : Type} {d : I → ℤ}
variable (b : ∀ i, Module.Basis {a // d a = i} F (K.H i))

private abbrev genB (a : I) : K.H (d a) := b _ ⟨a,rfl⟩

variable [Fintype I]

private lemma split :
    ∃ l : formal F d ⟶ₖ K, l.Linear F ∧ l.Qiso ∧
      ∀ a, l.H _ (gen F d a) = genB b a := by
  obtain ⟨l,hl,e⟩ := realize (R := F) (genB b)
  refine ⟨l,hl,fun i => ?_,e⟩
  rw [← (pack_bijective F d i).of_comp_iff]
  convert (b i).equivFun.symm.bijective using 1
  ext x
  rw [Function.comp_apply, H_pack hl e, Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl (by rintro ⟨a,rfl⟩ _; rfl)

variable (M : Cx.{1}) [M.Scalar F]

private def combine (k : ℤ) :
    (∀ a, M.H (k - d a)) →ₗ[F] Cx.Htensor F M K k :=
  ∑ a, (Cx.GrTensor.mk F (sub_add_cancel k (d a))).flip (genB b a) ∘ₗ LinearMap.proj a

private lemma combine_surj (k : ℤ) : Surjective (combine b M k) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z hz
  clear hz
  induction z using Cx.GrTensor.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mk i j h x y =>
    classical
    rw [← (b j).sum_repr y, map_sum]
    apply Submodule.sum_mem
    rintro ⟨a,rfl⟩ _
    rw [map_smul]
    apply Submodule.smul_mem
    obtain rfl : i = k - d a := by omega
    refine ⟨Pi.single a x, ?_⟩
    rw [combine, LinearMap.sum_apply, Finset.sum_eq_single a]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
      rfl
    · intro a' _ ne
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne ne, map_zero]
    · simp

end Frame

/-! ### Send criterion -/

variable {X Y Z : Scheme.{0}} {f : Z ⟶ X} {g : Z ⟶ Y}

lemma kunneth_of_send_aux {F : Type} [Field F]
    (hf : ∀ i, Module.Finite F (cohom F Y i))
    (hb : ∃ l u, ∀ i, i ∉ Set.Icc l u → Subsingleton (cohom F Y i))
    (hs : ∀ i, Bijective (send f (pull F g) i)) :
    (external F f g).Kunneth F := by
  obtain ⟨I,_,d,⟨b⟩⟩ := frame F (cochain F Y) hf hb
  obtain ⟨l,hl,ql,e⟩ := split b
  refine ⟨external_bilinear F f g, fun k => ?_⟩
  let T := (external F f g).kunnethMap (external_bilinear F f g) k
  let inv := combine b (cochain F X) k
  suffices Bijective (T ∘ inv) from
    ((show Bijective inv from
      ⟨Function.Injective.of_comp this.1, combine_surj _ _ _⟩).of_comp_iff T).mp this
  have q : (CxSh.Hom.const (EtSite X) l).Qiso := fun _ => ql
  have bl : Bijective (pushK X (i := k) l) := q.rg k
  convert (hs k).comp (bl.comp (join_bijective X F d k)) using 1
  funext x
  dsimp only [Function.comp_apply, T, inv]
  rw [combine, LinearMap.sum_apply, map_sum, EtaleHirsch.join_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.proj_apply,
    Cx.Pairing.kunnethMap_mk,
    pushK_act l hl, pushK_constant, e,
    send_act _ _ (pull_linear F F g), send_constant,
    external, Cx.Pairing.pre_H_apply]
  rfl

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma kunneth_of_send (hy : EtaleRealization.IsFinite Y ℓ)
    (hs : ∀ i, Bijective (send f (pull (ZMod ℓ) g) i)) :
    (external (ZMod ℓ) f g).Kunneth (ZMod ℓ) := by
  refine kunneth_of_send_aux (fun i => ?_) ?_ hs
  · have : Finite (cohom (ZMod ℓ) Y i) := by
      have h := hy.finite 1 i
      rw [pow_one] at h
      exact h
    exact Module.Finite.of_finite
  · obtain ⟨u,hu⟩ := hy.bdd
    refine ⟨0,u,fun i hi => ?_⟩
    rcases lt_or_ge i 0 with h|h
    · exact EtaleRealization.neg _ h
    · have a := hu i (lt_of_not_ge fun hh => hi ⟨h,hh⟩) 1
      rw [pow_one] at a
      exact a

lemma kunneth_proper [EtProperBaseChange.{0}] [EtaleRealization.Finiteness]
    {k : Type} [Field k] [IsAlgClosed k]
    {p : X ⟶ Sp k} {q : Y ⟶ Sp k} [IsProper q]
    (sq : IsPullback f g p q) (good : (ℓ : k) ≠ 0) :
    (external (ZMod ℓ) f g).Kunneth (ZMod ℓ) := by
  refine kunneth_of_send (EtaleRealization.Finiteness.proper q good)
    (bijective_send_pull ?_ sq.flip (fun p => (isStrictCenter_field p.center).etCenter))
  intro x
  exact (isOfFinAddOrder_of_finite x)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.Compact
