module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp

/-!
# Adelic extension and classical forms

Extend from K (also a version for arbitrary functions);
identify the K₁-fixed subspace.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane ModularForm CongruenceSubgroup Filter Topology
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.Modularity.A
open GLAd GLQr MixedTate.Modular

private def Covers (H : Subgroup GLAd) : Prop :=
  ∀ g, ∃ γ : GLQr, ∃ x : H, g = ad γ * x.val

private theorem extendFun' {H : Subgroup GLAd} (hH : Covers H)
    (ho : IsOpen (H : Set GLAd)) (k : ℤ)
    (F : H → ℍ → ℂ) (hs : IsLocallyConstant F)
    (hf : ∀ γ : GLQr, ad γ ∈ H →
      ∀ x y : H, y.val = ad γ * x.val → F y = F x ∣[k] adj γ.val) :
    ∃ v, IsLocallyConstant v ∧
      (∀ γ g, v (ad γ * g) = v g ∣[k] adj γ.val) ∧
      ∀ x : H, v x.val = F x := by
  have ex (g) : ∃ b, ∀ γ : GLQr, ∀ x : H, g = ad γ * x.val →
      b = F x ∣[k] adj γ.val := by
    obtain ⟨δ,y,rfl⟩ := hH g
    refine ⟨F y ∣[k] adj δ.val, ?_⟩
    intro γ x e
    have ey : y.val = ad (δ⁻¹ * γ) * x.val := by
      rw [map_mul, map_inv, mul_assoc, ← e, inv_mul_cancel_left]
    have hm : ad (δ⁻¹ * γ) ∈ H := by
      rw [show ad (δ⁻¹ * γ) = y.val / x.val from by rw [ey,mul_div_cancel_right]]
      exact H.div_mem y.prop x.prop
    rw [hf _ hm _ _ ey, ← SlashAction.slash_mul, ← adj_mul, ← Subgroup.coe_mul,
      mul_inv_cancel_left]
  choose v hv using ex
  refine ⟨v,?_,?_,fun x => by rw [hv _ 1 x (by simp), Subgroup.coe_one, adj_one,
    SlashAction.slash_one]⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro g
    obtain ⟨γ,x,rfl⟩ := hH g
    obtain ⟨U,hop,hx,h⟩ := hs.exists_open x
    refine ⟨((ad γ * ·) ∘ Subtype.val) '' U, ?_, ?_, ?_⟩
    · exact (isOpenMap_mul_left (ad γ)).comp ho.isOpenMap_subtype_val U hop
    · exact ⟨x,hx,rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      dsimp only [Function.comp_apply]
      rw [hv _ γ y rfl, hv _ γ x rfl, h y hy]
  · intro γ g
    obtain ⟨δ,x,rfl⟩ := hH g
    rw [hv _ _ _ rfl, ← mul_assoc, ← map_mul, hv _ _ _ rfl, ← SlashAction.slash_mul,
      ← adj_mul]
    rfl

private theorem cov_K1 (N : ℕ) [NeZero N] : Covers (K1 N) := by
  intro g
  obtain ⟨γ,x,hx,rfl⟩ := exists_K1 N g
  exact ⟨γ,⟨x,hx⟩,rfl⟩

private theorem cov_K : Covers K := K1_one ▸ cov_K1 1

/-- Bare extension, with no cusp condition. -/
theorem extendFun (k : ℤ) (F : K → ℍ → ℂ)
    (hs : IsLocallyConstant F)
    (hf : ∀ (γ : SL(2,ℤ)) (x y : K), y.val = ad (sl γ) * x.val →
      F y = F x ∣[k] γ⁻¹) :
    ∃ v, IsLocallyConstant v ∧
      (∀ γ g, v (ad γ * g) = v g ∣[k] adj γ.val) ∧
      ∀ x : K, v x.val = F x := by
  refine extendFun' cov_K co_K.isOpen k F hs fun γ hγ x y e => ?_
  obtain ⟨δ,rfl⟩ := (ad_mem_K γ).mp hγ
  rw [hf δ x y e, sl_qsl, adj_qsl, slash_qsl]

variable {k : ℕ}

private theorem cov_ext {H} (hc : Covers H) (v w : rep k)
    (h : ∀ x : H, v.val x.val = w.val x.val) : v = w := by
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨γ,x,rfl⟩ := hc g
  rw [(form v).slash, (form w).slash, h]

theorem ext (v w : rep k)
    (h : ∀ g ∈ K, v.val g = w.val g) : v = w :=
  cov_ext cov_K v w (fun x => h x.val x.prop)

private theorem make {H} (hc : Covers H) (F : H → ℍ → ℂ)
    (h : ∀ x, Global k (F x)) (hv : ∃ v, IsLocallyConstant v ∧
      (∀ γ g, v (ad γ * g) = v g ∣[(k:ℤ)] adj γ.val) ∧
      ∀ x : H, v x.val = F x) :
    ∃ v : rep k, ∀ x : H, v.val x.val = F x := by
  obtain ⟨v,hv,ev,h'⟩ := hv
  refine ⟨⟨v, ?_, ev, hv⟩,h'⟩
  intro g
  obtain ⟨γ,x,rfl⟩ := hc g
  rw [ev,h']
  exact (h _).slash _

theorem extend (F : K → ℍ → ℂ)
    (h : ∀ x, Global k (F x)) (hs : IsLocallyConstant F)
    (hf : ∀ (γ : SL(2,ℤ)) (x y : K), y.val = ad (sl γ) * x.val →
      F y = F x ∣[(k:ℤ)] γ⁻¹) :
    ∃ v : rep k, ∀ x : K, v.val x.val = F x :=
  make cov_K F h (extendFun _ F hs hf)

theorem val_fixed {H} (v : rep k) (hv : v ∈ (rep k).Fixed H)
    {g g'} (h : g⁻¹ * g' ∈ H) :
    v.val g' = v.val g := by
  have e : (rep k).ρ (g⁻¹ * g') v = v := hv ⟨_,h⟩
  rw [← mul_inv_cancel_left g g', ← val_ρ, e]

theorem val_sl (v : rep k) (γ : SL(2,ℤ)) (g) :
    v.val g ∣[(k:ℤ)] γ = v.val (ad (sl γ⁻¹) * g) := by
  rw [(form v).slash_sl, inv_inv]

variable {N : ℕ} [NeZero N]

theorem principal (v : rep k) (h : v ∈ (rep k).Fixed (Kp N)) (g) (hg : g ∈ K) :
    InvAt k Γ(N) (v.val g) := by
  intro γ hγ
  rw [val_sl]
  apply val_fixed v h
  rw [← mul_assoc]
  have e := Subgroup.mem_normalizer_iff.mp (Kp_normal N (K.inv_mem hg))
    (ad (sl γ⁻¹))
  rw [inv_inv] at e
  exact e.mp ((ad_mem_Kp ..).mpr ⟨_, Γ(N).inv_mem hγ, rfl⟩)

theorem one_inv (v : rep k) (h : v ∈ (rep k).Fixed (K1 N)) :
    InvAt k (Gamma1 N) (v.val 1) := by
  intro γ hγ
  rw [val_sl]
  apply val_fixed v h
  rw [inv_one,mul_one,one_mul]
  exact (ad_mem_K1 ..).mpr ⟨_, (Gamma1 N).inv_mem hγ, rfl⟩

theorem fixed_ext {v w : rep k}
    (hv : v ∈ (rep k).Fixed (K1 N)) (hw : w ∈ (rep k).Fixed (K1 N))
    (h : v.val 1 = w.val 1) : v = w := by
  refine cov_ext (cov_K1 N) v w (fun x => ?_)
  have hx : (1:GLAd)⁻¹ * x.val ∈ K1 N := by rw [inv_one,one_mul]; exact x.prop
  rw [val_fixed v hv hx, val_fixed w hw hx, h]

theorem classical_exists (f : CuspForm (Gamma1 N) (k:ℤ)) :
    ∃ v : rep k, v ∈ (rep k).Fixed (K1 N) ∧ v.val 1 = f := by
  obtain ⟨v,hv⟩ := make (cov_K1 N) (fun _ => f) (fun _ => of_gamma1 f)
    (extendFun' (cov_K1 N) (co_K1 N).isOpen _ _ (.const _) (fun γ hγ _ _ _ => by
      obtain ⟨δ,hδ,rfl⟩ := (ad_mem_K1 ..).mp hγ
      rw [sl_qsl,adj_qsl,slash_qsl, invAt f _ ((Gamma1 N).inv_mem hδ)]))
  refine ⟨v, fun g => ?_, hv 1⟩
  refine cov_ext (cov_K1 N) ((rep k).ρ g.val v) v (fun x => ?_)
  rw [val_ρ,hv]
  exact hv (x*g)

theorem classical_equiv (k N : ℕ) [NeZero N] :
    ∃ e : (rep k).Fixed (K1 N) ≃ₗ[ℂ] CuspForm (Gamma1 N) (k:ℤ),
      ∀ v, ⇑(e v) = v.val.val 1 := by
  let L : (rep k).Fixed (K1 N) →ₗ[ℂ] CuspForm (Gamma1 N) (k:ℤ) :=
    { toFun := fun v => ((form v.val).isGlobal 1).bundle (one_inv _ v.prop)
      map_add' := fun _ _ => DFunLike.ext _ _ fun _ => rfl
      map_smul' := fun _ _ => DFunLike.ext _ _ fun _ => rfl }
  refine ⟨LinearEquiv.ofBijective L ⟨?_,?_⟩, fun _ => rfl⟩
  · intro v w h
    exact Subtype.ext (fixed_ext v.prop w.prop (congrArg DFunLike.coe h))
  · intro f
    obtain ⟨v,hv,e⟩ := classical_exists f
    exact ⟨⟨v,hv⟩, DFunLike.coe_injective e⟩

end OAI.NumberTheory.Transcendence.Modularity.A
