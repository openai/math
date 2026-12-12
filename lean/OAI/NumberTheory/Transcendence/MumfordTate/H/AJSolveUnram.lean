module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolveExtension
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Arith.Local.Wild

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Groups Matrix Arith.Local Filter

variable {K : IntermediateField ℚ ℂ} {P : H.Pred K}
  {b : Type} [DecidableEq b] [Fintype b] {Y : Sys K b}

private structure Clean (Y : Sys K b) (ℓ p : Nat.Primes) (ι : qbar →+* Qpbar p) : Prop where
  ne : ℓ.val ≠ p.val
  trivial (σ : localGal K ι) (hσ : σ.val ∈ inertia p) : Y.rho ℓ (resK K ι σ) = 1
  avoid (σ) (hσ : IsGeoFrobK K ι σ) :
    ¬ (Y.rho ℓ σ).val.charpoly.IsRoot (resCard K ι : ℂ)⁻¹

private lemma clean [NumberField K] {φ : Phi}
    (hu : Y.GoodEtale) (ht : Y.TraceAgreement φ) (hp : Y.CrPure φ (-1))
    (ℓ : Nat.Primes) : ∀ᶠ p in cofinite, ∀ ι, Clean Y ℓ p ι := by
  filter_upwards [hu, ht 1 Y.isHom_id, hp, eventually_cofinite_ne ℓ] with p hU hT hP hne
  intro ι
  refine ⟨fun e => hne.symm (Subtype.ext e), fun σ hσ =>
    hU ℓ hne.symm ι σ.val hσ _ (resQ_apply ι σ.val), fun σ hσ e => ?_⟩
  obtain ⟨_,c,r⟩ := hT ι
  have h := hP ι (resCard K ι : ℂ)⁻¹ (by
    have pe := c.trans (r ℓ hne.symm σ hσ).symm
    simp at pe
    exact pe.symm ▸ e)
  have q : 1 < (resCard K ι : ℝ) := by exact_mod_cast one_lt_resCard K ι
  simp [inv_pow] at h
  nlinarith

private lemma eval_cancel (A : Matrix b b ℂ) (C : Matrix b Unit ℂ) {q : ℂ} (hne : q ≠ 0)
    (h : ¬ A.charpoly.IsRoot q⁻¹) (e : A * (q • C) = C) : C = 0 := by
  rw [Polynomial.IsRoot, eval_charpoly] at h
  let M := scalar b q⁻¹ - A
  have ee : M * (q • C) = 0 := by
    unfold M
    rw [Matrix.sub_mul, e, scalar_apply]
    ext; simp [hne]
  have ez : q • C = 0 := by
    rw [← Matrix.one_mul (q • C), ← Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h),
      Matrix.mul_assoc, ee, Matrix.mul_zero]
  exact (smul_eq_zero.mp ez).resolve_left hne

variable {ℓ p : Nat.Primes} {ι : qbar →+* Qpbar p.val}

private lemma tame {g} (hg : IsGeoFrobAt K ι g) (hne : ℓ.val ≠ p.val)
    (f : localGal K ι → ℂ)
    (add : ∀ (u v : localGal K ι), (u : GQp p) ∈ inertia p → f (u * v) = f u + f v)
    (F : localGal K ι → ℚ_[ℓ]) (con : Continuous F) (lift : ∀ x, stdEmb ℓ.val (F x) = f x)
    (u v : localGal K ι) (hu : u.val ∈ inertia p) (he : v.val = g⁻¹ * u * g) :
    f v = resCard K ι * f u := by
  have hv : v.val ∈ inertia p := by
    rw [he]
    exact Subgroup.Normal.conj_mem' inferInstance _ hu _
  let j : localInertia K ι →* localGal K ι := Subgroup.inclusion inf_le_right
  have jc : Continuous j := continuous_subtype_val.subtype_mk _
  have h : F v = resCard K ι * F u :=
    hg.tame hne _ (con.comp jc) (fun x y => (stdEmb ℓ.val).injective (by
      simp only [Function.comp_apply, map_mul, map_add, lift]
      exact add _ _ x.prop.1))
      ⟨u.val, hu, u.prop⟩ ⟨v.val, hv, v.prop⟩ he
  rw [← lift, ← lift, h, map_mul, map_natCast]

private lemma no_ram [NumberField K] (H : Good P)
    (x : Extension P (RSys.unit K (RI K)) Y) (cl : Clean Y ℓ p ι)
    (u : localGal K ι) (hu : u.val ∈ inertia p) :
    x.X.rho ℓ (resK K ι u) = 1 := by
  obtain ⟨g',hg⟩ := exists_geoFrobAt K ι
  let g : localGal K ι := ⟨g',hg.1⟩
  let v := g⁻¹ * u * g
  let r := resK K ι
  let f a := x.cochain ℓ (r a)
  have eu := H.etale H.unit
  have ex := H.etale x.mem
  have cross (a b) : f (a*b) = f a + (Y.rho ℓ (r a)).val * f b := by
    rw [add_comm]
    simp [f, x.crossed_cochain ex]
  have add (a b : localGal K ι) (ha : a.val ∈ inertia p) : f (a*b) = f a + f b := by
    rw [cross, cl.trivial a ha, Units.val_one, Matrix.one_mul]
  have et : f v = (resCard K ι : ℂ) • f u := by
    ext i j
    refine tame hg cl.ne (fun a => f a i j) (fun a b h => by rw [add a b h]; rfl)
      (fun a => x.cocycle ℓ (r a) i j)
      (((x.continuous_cocycle eu ex ℓ).comp (continuous_resK K ι)).matrix_elem i j)
      (fun a => ?_) u v hu rfl
    change embM ℓ (x.cocycle ℓ (r a)) i j = _
    simp [x.embM_cocycle eu ex, f]
  have hz : f u = 0 := by
    refine eval_cancel _ _ (by exact_mod_cast (one_lt_resCard K ι).ne_zero)
      (cl.avoid (r g) ((isGeoFrobK_iff ..).mpr ⟨g,hg.2,rfl⟩)) ?_
    rw [← et, ← add_right_inj (f g), ← cross,
      show g * v = u * g by simp [v, ← mul_assoc], add u g hu, add_comm]
  apply Units.ext
  rw [x.rho, cl.trivial u hu, show x.cochain ℓ (resK K ι u) = 0 from hz]
  simp

lemma exists_unram [NumberField K] (H : Good P) (hy : P Y) {φ : Phi}
    (hu : Y.GoodEtale) (ht : Y.TraceAgreement φ) (hp : Y.CrPure φ (-1))
    (ℓ : Nat.Primes) :
    ∃ S, Unram P ℓ S Y := by
  refine ⟨⟨fun p ι => ¬ Clean Y ℓ p ι,
      (clean hu ht hp ℓ).mono fun _ h ι => not_not.mpr (h ι)⟩,
    ⟨hy, ?_⟩, fun x => ⟨x.mem, ?_⟩⟩
  · rintro _ ⟨_,_,hc,u,hu,rfl⟩
    exact Clean.trivial (not_not.mp hc) u hu
  · rintro _ ⟨_,_,hc,u,hu,rfl⟩
    exact no_ram H x (not_not.mp hc) u hu

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
