module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConcreteDefs
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Cr
import OAI.NumberTheory.Transcendence.Arith.Local.Tate

/-!
# Concrete p-adic inputs to comparison

* Filtration via a dual test.
* Character lemma: we only need lines stable at 2. Produce a period
  for the character via de Rham comparison; its leading symbol is
  a period for a twist, then apply character theory.
* Crystalline invariance and integrality consequences.

This completes the assembly of the G geometry package.
-/

namespace OAI.NumberTheory.Transcendence

open Matrix Groups Arith.Local MumfordTate Deep

variable {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys ⊥ n}

namespace Groups.RSys

omit [DecidableEq n] in
lemma mem_of_dot_rat {K : IntermediateField ℚ ℂ} {S : Submodule ℂ (n → ℂ)} {v}
    (hd : DefinedOver K (SetLike.coe S))
    (h : ∀ w : n → K, vecMap (algebraMap K ℂ) w ∈ dotPerp S →
      vecMap (algebraMap K ℂ) w ⬝ᵥ v = 0) : v ∈ S := by
  rw [← Submodule.span_singleton_le_iff_mem, ← dotPerp_le_iff]
  refine hd.dotPerp.le_of_rat ?_
  intro _ hw hr
  obtain ⟨w, rfl⟩ := isRationalPoint_vec_iff.mp hr
  rw [mem_dotPerp]
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [dotProduct_smul, h w hw, smul_zero]

public lemma FilteredPeriod.col_iff {K : IntermediateField ℚ ℂ} [NumberField K] {X : Sys K n}
    {p : Nat.Primes} {ι : qbar →+* Qpbar p} {P : GL n (BD p)}
    (h : X.FilteredPeriod p ι P) (hm : X.IsMHS RI.hod) (i : ℤ) (v : n → Qpbar p) :
    pEmbedAlg p ι ∘ v ∈ X.FdR RI.hod i ↔
      ∀ a, ((P⁻¹).val *ᵥ (algebraMap (Qpbar p) _ ∘ v)) a ∈ BD.fil p i := by
  refine ⟨h.col i v, fun hv => mem_of_dot_rat (hm.defined_FdR i) ?_⟩
  intro w₀ hw
  let w := emb K ι ∘ w₀
  have ew : pEmbedAlg p ι ∘ w = vecMap (algebraMap K ℂ) w₀ := funext fun _ => pEmbedAlg_emb ..
  have hr := h.row (1-i) w (by rw [ew, sub_sub_cancel]; exact mem_dotPerp.mp hw)
  let f := algebraMap (Qpbar p) (BD p)
  have hs : ((f ∘ w) ᵥ* P.val) ⬝ᵥ ((P⁻¹).val *ᵥ (f ∘ v)) ∈ BD.fil p (1-i+i) :=
    Submodule.sum_mem _ (fun a _ => BD.mul_fil (hr a) (hv a))
  rw [dotProduct_mulVec, vecMul_vecMul, Units.mul_inv, vecMul_one,
    ← RingHom.map_dotProduct, sub_add_cancel, BD.alg_fil] at hs
  rw [← ew, ← RingHom.map_dotProduct, hs.resolve_left (by omega), map_zero]

public lemma IsDeRham.filtrationLemma (hx : X.IsDeRham) : X.FiltrationLemma := by
  intro v hv hd he
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨ι⟩ := (inferInstance : Nonempty (qbar →+* Qpbar p))
  let := (pEmbedAlg p ι).toAlgebra
  obtain ⟨x, hx'⟩ := isRationalPoint_vec_iff.mp (hd.of_rat (Qpbar p))
  obtain ⟨w, hw⟩ := isRationalPoint_vec_iff.mp (hv.of_rat (Qpbar p))

  rw [← gl_inv_mulVec_cancel X.P v, ← hx', ← mem_glSub]
  refine ((hx.filtered p ι).col_iff hx.mhs 0 x).mpr ?_
  have hcomp (z : n → Qpbar p) :
      vecMap (pEmbed p ι) (algebraMap _ _ ∘ z) =
        vecMap (algebraMap (Qpbar p) ℂ) z := rfl
  have e : ((X.ppD p ι)⁻¹).val *ᵥ (algebraMap _ _ ∘ x) = algebraMap _ _ ∘ w := by
    apply vecMap_injective (pEmbed p ι)
    rw [vecMap_mulVec, hx.ppD_inv, hcomp, hx', ← he p ι, gl_inv_mulVec_cancel,
      hcomp, hw]
  intro a
  rw [e]
  exact (BD.alg_fil (w a) 0).mpr (.inl le_rfl)

lemma character_aux {G : Type} [Group G] [TopologicalSpace G]
    {F : Type} [NontriviallyNormedField F]
    (ρ : G →ₜ* GL n F) (v : n → F) (hv : v ≠ 0)
    (hs : ∀ g, (ρ g).val *ᵥ v ∈ F ∙ v) :
    ∃ χ : G →ₜ* Fˣ, ∀ g, (ρ g).val *ᵥ v = (χ g).val • v := by
  choose c hc using fun g => Submodule.mem_span_singleton.mp (hs g)
  let f : G →* F := {
    toFun := c
    map_one' := smul_left_injective F hv (by dsimp only; rw [hc, map_one, Units.val_one,
      one_mulVec, one_smul])
    map_mul' x y := smul_left_injective F hv (by dsimp only; rw [hc, map_mul, Units.val_mul,
      ← mulVec_mulVec, ← hc, mulVec_smul, ← hc, smul_smul, mul_comm])
  }
  refine ⟨⟨f.toHomUnits, ?_⟩, fun g => (hc g).symm⟩
  have h : Continuous c := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have e : c = fun g => ((ρ g).val *ᵥ v) i / v i :=
      funext fun g => (eq_div_iff hi).mpr (congrFun (hc g) i)
    rw [e]
    exact ((continuous_apply i).comp
      ((Units.continuous_val.comp ρ.continuous).matrix_mulVec continuous_const)).div_const _
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simp only [Units.val_inv_eq_inv_val]
  exact h.inv₀ fun g => (f.toHomUnits g).ne_zero

lemma period_aux (hx : X.IsDeRham) (p : Nat.Primes) (v : n → ℂ)
    (hv : v ≠ 0) (hr : IsRationalPoint ℚ v)
    (hs : ∀ σ, (X.rho p σ).val *ᵥ v ∈ ℂ ∙ v) (ι : qbar →+* Qpbar p) :
    ∃ (χ : GQ →ₜ* ℚ_[p]ˣ) (x : BD p),
      (∀ σ, (X.rho p σ).val *ᵥ v = stdEmb p (χ σ.val).val • v) ∧
      x ≠ 0 ∧ ∀ g : GQp p, BD.act g x = (χ (resQ ι g)).val • x := by
  let := (stdEmb p).toAlgebra
  obtain ⟨w, hw⟩ := isRationalPoint_vec_iff.mp (hr.of_rat ℚ_[p])
  change vecMap (stdEmb p) w = v at hw
  have hne : w ≠ 0 := by rintro rfl; exact hv (hw.symm.trans (map_zero _))
  have he (σ) :
      vecMap (stdEmb p) ((X.rhoAdic p σ).val *ᵥ w) = (X.rho p σ).val *ᵥ v := by
    rw [vecMap_mulVec, hw, ← hx.etale.map_rhoAdic]
    rfl
  have hstable (σ) : (X.rhoAdic p σ).val *ᵥ w ∈ ℚ_[p] ∙ w := by
    rw [← vecMap_mem_vecSpan_iff (stdEmb p), he, vecSpan_span_singleton, hw]
    exact hs σ
  obtain ⟨ψ, hψ⟩ := character_aux (hx.etale.rhoAdicHom p) w hne hstable

  change ∀ σ, (X.rhoAdic p σ).val *ᵥ w = _ at hψ
  let f := algebraMap ℚ_[p] (BD p)
  let W := vecMap f w
  let y := (X.ppD p ι).val *ᵥ W
  have hy : y ≠ 0 := by
    intro e
    apply hne
    apply vecMap_injective f
    apply minj_gl (X.ppD p ι)
    rw [map_zero, mulVec_zero]
    exact e
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  let j : GQ →ₜ* GK ⊥ :=
    ⟨⟨⟨fun g => ⟨g, by simp⟩, rfl⟩, fun _ _ => rfl⟩, continuous_id.subtype_mk (by simp)⟩
  refine ⟨ψ.comp j, y i, fun σ => ?_, hi, fun g => ?_⟩
  · rw [← he, hψ, map_smulₛₗ, hw]
    rfl

  let g' : localGal ⊥ ι := ⟨g, by simp⟩
  let σ := resK ⊥ ι g'
  let a := (BD.act g).toRingEquiv.toRingHom
  have eq : (X.ppD p ι).val.map a =
      (X.ppD p ι).val * (X.rhoAdic p σ).val.map f :=
    congrArg Units.val (hx.equivariant p ι g')
  have hy' : vecMap a y = f (ψ σ).val • y := by
    have hw' : vecMap a W = W := funext fun k => (BD.act g).commutes (w k)
    dsimp only [y]
    rw [vecMap_mulVec, hw', eq, ← mulVec_mulVec, ← vecMap_mulVec, hψ, map_smulₛₗ, mulVec_smul]
  rw [Algebra.smul_def]
  exact congrFun hy' i

lemma square_aux (χ : GQ →ₜ* ℚ_[2]ˣ) (ι : qbar →+* Qpbar 2) (x : BD 2)
    (hne : x ≠ 0)
    (h : ∀ g : GQp 2, BD.act g x = (χ (resQ ι g)).val • x) :
    ∃ a : ℤ, ∀ σ, ((cycQ 2 σ).val : ℚ_[2]) ^ a * (χ σ).val ^ 2 = 1 := by
  let : Tate := Tate.assemblyStep
  let c := (algebraMap ℤ_[2] ℚ_[2]).toMonoidHom
  let κ := (Units.map c).comp (cycQ 2)
  have hc : Continuous κ := (Units.continuous_map (f := c) continuous_subtype_val).comp
    (continuous_cycQ 2)
  obtain ⟨i, hi, hi'⟩ := BD.jump hne
  let e := FontaineBase.root 2 (integers ℂ_[2])
  let δ := κ ^ (-i) * χ.toMonoidHom
  have hd (σ) : (δ σ).val = ((cycQ 2 σ).val : ℚ_[2]) ^ (-i) * (χ σ).val := by
    dsimp only [δ]
    rw [MonoidHom.mul_apply, MonoidHom.zpow_apply, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rfl
  have hdc : Continuous δ := by
    change Continuous (fun σ => (κ ^ (-i)) σ * χ σ)
    simp_rw [MonoidHom.zpow_apply]
    exact (hc.zpow (-i)).mul χ.continuous
  have square := Tate.chi_sq_eq_one δ hdc ι (BD.symbol e i x)
    (_root_.mt (BD.symbol_zero e hi).mp hi') (fun g => by
      rw [BD.symbol_act e hi, h, LinearMap.map_smul_of_tower, smul_smul, hd, cycQ_resQ])
  refine ⟨-i * 2, fun σ => ?_⟩
  rw [_root_.zpow_mul, zpow_ofNat, ← mul_pow, ← hd,
    ← Units.val_pow_eq_pow_val, square, Units.val_one]

public lemma IsDeRham.characterLemma (hx : X.IsDeRham) {t : Sys ⊥ Unit} (ht : t.EtTate) :
    X.CharacterLemma t := by
  unfold CharacterLemma
  intro p v hv hr hs
  obtain ⟨ι⟩ := (inferInstance : Nonempty (qbar →+* Qpbar p))
  obtain ⟨χ, x, he, hne, h⟩ := period_aux hx p v hv hr hs ι
  obtain ⟨a, ha⟩ := square_aux χ ι x hne h
  refine ⟨a, fun σ => ?_⟩
  rw [tateTwist_rho, gl_smul_val, Units.val_zpow_eq_zpow_val, gl1_val,
    ht, smul_mulVec, tens_rho, glTens_val]
  dsimp only
  rw [kronecker_mulVec_vecTensor, he, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, smul_smul, mul_assoc, ← sq, ← map_pow, ← map_zpow₀, ← map_mul]
  have hsq : ((cycQ p σ.val).val : ℚ_[p]) ^ a * (χ σ.val).val ^ 2 = 1 := ha σ.val
  rw [hsq, map_one, one_smul]

end Groups.RSys

namespace MumfordTate.G

public lemma RealGeo.inverse {geo t} (h : RealGeo geo t) :
    AllSys geo (fun _ _ _ _ _ Y => ∀ᶠ p in Filter.cofinite, ∀ ι, Y.InverseCrystalline p ι) :=
  fun Y hy => (h.crystalline Y hy).mono fun _ hp ι => (hp ι).inverse

public lemma RealGeo.geometry {geo t} (h : RealGeo geo t) :
    Geometry geo t pPhi where
  toNumerical := h.toNumerical
  valid := pPhi_valid
  crFixed Y hy := (h.deRham Y hy).crFixed (h.inverse Y hy)
  crIntegral Y hy := (h.deRham Y hy).crIntegral (h.inverse Y hy)
  filtration Y hy := (h.deRham Y hy).filtrationLemma
  character Y hy := (h.deRham Y hy).characterLemma h.etTate

public theorem RealGeoTheorem.assemblyStep : RealGeoTheorem :=
  fun _ _ => RealGeo.geometry

end MumfordTate.G
end OAI.NumberTheory.Transcendence
