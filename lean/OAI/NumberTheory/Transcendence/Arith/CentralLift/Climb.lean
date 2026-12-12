module

public import OAI.NumberTheory.Transcendence.Arith.CentralLift.Ninety
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Data.Nat.Prime.Int

/-!
# One cyclic descent step

An elementary group-theoretic formulation of the cyclic descent used in
the injectivity of Brauer localization. We work with graphs of twisted
characters in a semidirect product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CentralLift

open Filter Topology Subgroup SemidirectProduct
open scoped Pointwise

variable {E : Type*} [Group E]

abbrev SD (π : E →* GQ) := qbarˣ ⋊[spin.comp π] E

variable {π : E →* GQ}

def Fixes (π : E →* GQ) (H : Subgroup E) (r : qbarˣ) : Prop :=
  ∀ g ∈ H, spin (π g) r = r

def nrm (g : GQ) (p : ℕ) : qbarˣ →* qbarˣ :=
  ∏ i ∈ Finset.range p, (spin (g^i)).toMonoidHom

lemma nrm_apply (g : GQ) (p : ℕ) (r : qbarˣ) :
    nrm g p r = ∏ i ∈ Finset.range p, spin (g^i) r := by
  simp [nrm,MonoidHom.finsetProd_apply]

private lemma push (y : SD π) (a : qbarˣ) :
    y * inl a = inl (spin (π (rightHom y)) a) * y :=
  SemidirectProduct.ext (by simp [mul_comm]) (by simp)

private lemma scalar_pow (y : SD π) (a : qbarˣ) (p : ℕ) :
    (inl a * y)^p = inl (nrm (π (rightHom y)) p a) * y^p := by
  induction p with
  | zero => simp [nrm_apply]
  | succ p ih =>
    rw [pow_succ,pow_succ,ih,mul_assoc,←mul_assoc (y^p),push,map_pow,map_pow,
      nrm_apply,nrm_apply,Finset.prod_range_succ,map_mul]
    simp only [mul_assoc]

private lemma scalar_exists (x y : SD π) (h : rightHom x = rightHom y) :
    ∃ a, x = inl a * y :=
  ⟨x.left / y.left, SemidirectProduct.ext (by simp [-map_div]) (by simpa [-map_div] using h)⟩

variable [TopologicalSpace E]
variable {χ : π.ker →* qbarˣ} {H D : Subgroup E} {B C : Subgroup (SD π)}

/-- Continuous twisted character extending χ (on H∩ker π), as a subgroup graph. -/
structure Graph (χ : π.ker →* qbarˣ) (H : Subgroup E) (B : Subgroup (SD π)) : Prop where
  right {x} : x ∈ B → rightHom x ∈ H
  above {g} : g ∈ H → ∃ x ∈ B, rightHom x = g
  inj {x y} : x ∈ B → y ∈ B → rightHom x = rightHom y → x = y
  value {x} (hx : x ∈ B) (hk : rightHom x ∈ π.ker) : x.left = χ ⟨_,hk⟩
  near : ∀ᶠ g in 𝓝 (1 : E), g ∈ H → inr g ∈ B

namespace Graph

section

/- If y and y' both conjugate a graph to another on a subgroup, their ratio
(a scalar if they have the same projection) is fixed on that subgroup. -/

private lemma fixed_of_pair (gc : Graph χ D C) {u : SD π} {a : qbarˣ}
    (hu : u ∈ C) (hu' : inl a * u * (inl a)⁻¹ ∈ C) :
    spin (π (rightHom u)) a = a := by
  have e := gc.inj hu hu' (by rw [map_mul,map_mul,map_inv,rightHom_inl]; group)
  apply inl_injective (φ := spin.comp π)
  apply mul_right_cancel (b := u)
  rw [←push]
  exact (eq_mul_inv_iff_mul_eq.mp e)

variable [IsTopologicalGroup E]

/-- Align graphs over a compact common subgroup, after conjugating by g downstairs. -/
private lemma align (gb : Graph χ H B) (gc : Graph χ D C) (hc : Continuous π)
    (hz : π.ker ≤ center E)
    (hf : ∀ k, Fixes π ⊤ (χ k))
    (K : Subgroup E) [CompactSpace K] (g : E)
    (hH : ∀ t ∈ K, g⁻¹ * t * g ∈ H) (hD : K ≤ D) :
    ∃ y : SD π, rightHom y = g ∧
      ∀ u, rightHom u ∈ K → (y⁻¹ * u * y ∈ B ↔ u ∈ C) := by
  let r : SD π := inr g
  choose u hu eu using (fun t : K => gb.above (hH t t.prop))
  choose v hv ev using (fun t : K => gc.above (hD t.prop))
  let w (t) := r * u t * r⁻¹
  have ew t : rightHom (w t) = (t : E) := by
    unfold w
    rw [map_mul,map_mul,map_inv,eu,show rightHom r = g from rfl]
    group
  choose f ef using (fun t => scalar_exists (v t) (w t) (by rw [ev,ew]))
  have hm (s t : K) : f (s*t) = f s * spin (π s) (f t) := by
    have um : u (s*t) = u s * u t :=
      gb.inj (hu _) (mul_mem (hu s) (hu t)) (by
        rw [map_mul, eu, eu, eu, MulMemClass.coe_mul]
        group)
    have wm : w (s*t) = w s * w t := by unfold w; rw [um]; group
    apply inl_injective (φ := spin.comp π)
    apply mul_right_cancel (b := w (s*t))
    rw [←ef,map_mul,wm,mul_assoc,←mul_assoc _ (w s),←ew s,←push,mul_assoc (w s),←ef t,
      ←mul_assoc,←ef s]
    exact gc.inj (hv _) (mul_mem (hv _) (hv _)) (by rw [map_mul,ev,ev,ev]; rfl)
  have feq {t} (he : v t = w t) : f t = 1 :=
    inl_injective (φ := spin.comp π)
      (mul_right_cancel (b := w t) (by rw [←ef,he,map_one,one_mul]))
  have ho : ∀ᶠ t in 𝓝 (1 : K), f t = 1 := by
    have h : Tendsto (fun t : K => g⁻¹ * (t : E) * g) (𝓝 1) (𝓝 1) := by
      simpa using ((continuous_subtype_val (p := fun t => t ∈ K)).const_mul g⁻¹ |>.mul_const g).tendsto 1
    filter_upwards [h.eventually gb.near,
      (continuous_subtype_val.tendsto (1 : K)).eventually gc.near] with t ht ht'
    apply feq
    unfold w r
    rw [gb.inj (hu t) (ht (hH _ t.prop)) (eu t), gc.inj (hv t) (ht' (hD t.prop)) (ev t),
      map_mul,map_mul,map_inv]
    group
  have hk (t : K) (ht : π t = 1) : f t = 1 := by
    apply feq
    refine SemidirectProduct.ext ?_ ((ev t).trans (ew t).symm)
    let k : π.ker := ⟨t,ht⟩
    have eu' : rightHom (u t) = (t : E) := by
      rw [eu, mem_center_iff.mp (hz k.prop) g⁻¹]
      group; rfl
    have vu : (u t).left = χ k :=
      (gb.value (hu t) (by rw [eu']; exact ht)).trans (congrArg χ (Subtype.ext eu'))
    have vv : (v t).left = χ k :=
      (gc.value (hv t) (by rw [ev]; exact ht)).trans (congrArg χ (Subtype.ext (ev t)))
    simpa [vv,w,r,vu] using (hf k g trivial).symm
  obtain ⟨a,ha⟩ := ninety (π.comp K.subtype) (hc.comp continuous_subtype_val) f hm ho hk
  let y := inl a * r
  have ry : rightHom y = g := by simp [y,r]
  refine ⟨y,ry,fun z hz' => ?_⟩
  let t : K := ⟨_,hz'⟩
  have e : v t * inl a = inl a * w t := by
    rw [ef,mul_assoc,push,←mul_assoc,←map_mul,ew,
      eq_div_iff_mul_eq'.mp (show f t = a / spin (π t) a from ha t)]
  have e' : y⁻¹ * v t * y = u t := by
    unfold y
    rw [mul_assoc,←mul_assoc (v t),e]
    unfold w
    group
  constructor
  · intro hz
    have ze := gb.inj hz (hu t) (by rw [map_mul,map_mul,map_inv,ry,eu])
    rw [mul_left_cancel (mul_right_cancel (ze.trans e'.symm))]
    exact hv t
  · intro hz
    rw [gc.inj hz (hv t) (ev t).symm,e']
    exact hu t

end

private lemma adjoin (gb : Graph χ H B) (hb : π.ker ≤ H) (ho : IsOpen (H : Set E))
    {p : ℕ} (hp : p.Prime) {y : SD π} (hy : y ∈ normalizer B)
    (hyp : y^p ∈ B) (hg : rightHom y ∉ H) :
    Graph χ (zpowers (rightHom y) ⊔ H) (zpowers y ⊔ B) := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have res {x} (hx : x ∈ zpowers y ⊔ B) (he : rightHom x ∈ H) : x ∈ B := by
    rw [←SetLike.mem_coe, coe_mul_of_left_le_normalizer_right _ _ (zpowers_le.mpr hy)] at hx
    obtain ⟨_,⟨z,rfl⟩,u,hu,rfl⟩ := hx
    rw [map_mul,mul_mem_cancel_right (gb.right hu),map_zpow] at he
    have dv : (p : ℤ) ∣ z := by
      by_contra h
      obtain ⟨a,b,e⟩ := hp'.coprime_iff_not_dvd.mpr h
      apply hg
      rw [←zpow_one (rightHom y), ←e,zpow_add,zpow_mul',zpow_mul' _ b,
        zpow_natCast,←map_pow]
      exact mul_mem (H.zpow_mem (gb.right hyp) a) (H.zpow_mem he b)
    obtain ⟨k,rfl⟩ := dv
    beta_reduce
    rw [zpow_mul,zpow_natCast]
    exact mul_mem (B.zpow_mem hyp _) hu
  have heB : B.map rightHom = H :=
    le_antisymm (Subgroup.map_le_iff_le_comap.mpr (fun _ hx => gb.right hx))
      (fun _ hx => gb.above hx)
  have he : (zpowers y ⊔ B).map rightHom = zpowers (rightHom y) ⊔ H := by
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,heB]
  refine ⟨fun hx => Subgroup.map_le_iff_le_comap.mp he.le hx, fun hg => he.ge hg, ?_,
    fun hx hk => gb.value (res hx (hb hk)) hk, ?_⟩
  · intro x z hx hz e
    have e' : rightHom (x / z) = 1 := by rw [map_div,div_eq_one, e]
    exact div_eq_one.mp (gb.inj (res (div_mem hx hz) (by rw [e']; exact H.one_mem))
      B.one_mem (by rw [e',map_one]))
  · filter_upwards [ho.mem_nhds H.one_mem,gb.near] with g hg he _
    exact mem_sup_right (he hg)

/-- The scalar obstruction is a local norm. -/
private lemma isLocal [IsTopologicalGroup E]
    (gb : Graph χ H B) (gc : Graph χ D C)
    (hc : Continuous π) (hz : π.ker ≤ center E)
    (hf : ∀ k, Fixes π ⊤ (χ k))
    (hcpt : IsCompact (↑(H ⊓ D) : Set E))
    {y : SD π} (hy : y ∈ normalizer B) (hd : rightHom y ∈ D)
    (p : ℕ) {r : qbarˣ} (ro : (inl r)⁻¹ * y^p ∈ B) :
    ∃ a, Fixes π (H ⊓ D) a ∧ nrm (π (rightHom y)) p a = r := by
  have := isCompact_iff_compactSpace.mp hcpt
  obtain ⟨w,rw',al⟩ := align gc gb hc hz hf (H ⊓ D) 1 (fun t ht => by simpa using ht.2) inf_le_left
  obtain ⟨z,hz,rz⟩ := gc.above hd
  let u := w * z * w⁻¹
  have ru : rightHom u = rightHom y := by
    unfold u; rw [map_mul,map_mul,map_inv,rw',rz]; group
  obtain ⟨a,ha⟩ := scalar_exists y u ru.symm
  refine ⟨a, ?_, ?_⟩
  · intro t ht
    obtain ⟨b,hb,rb⟩ := gb.above ht.1
    have h' := (mem_normalizer_iff''.mp hy b).mp hb
    have hy' : rightHom (y⁻¹ * b * y) ∈ H ⊓ D :=
      ⟨gb.right h', by rw [map_mul,map_mul,map_inv,rb]; exact D.mul_mem (D.mul_mem (D.inv_mem hd) ht.2) hd⟩
    have e := mul_mem (mul_mem hz ((al _ hy').mpr h')) (inv_mem hz)
    have aa : inl (a⁻¹) * b * (inl (a⁻¹))⁻¹ ∈ B := by
      refine (al _ (by
        simpa only [map_mul,map_inv,rightHom_inl,rb,inv_one,one_mul,mul_one] using ht)).mp ?_
      rw [map_inv]
      rw [ha] at e
      unfold u at e
      convert e using 1
      group
    simpa only [rb,map_inv,inv_inj] using gb.fixed_of_pair hb aa
  · have rp : rightHom (u^p) = rightHom ((inl r)⁻¹ * y^p) := by
      rw [map_pow,ru,map_mul,map_pow,map_inv,rightHom_inl]; group
    have up : u^p ∈ B := by
      refine (al _ ⟨rp.symm ▸ gb.right ro, by rw [map_pow,ru]; exact D.pow_mem hd p⟩).mp ?_
      unfold u
      rw [conj_pow]
      simpa [mul_assoc] using C.pow_mem hz p
    have eq := gb.inj up ro rp
    rw [ha,scalar_pow,ru] at eq
    exact inl_injective (mul_right_cancel ((eq_inv_mul_iff_mul_eq.mp eq).symm))

omit [TopologicalSpace E] in
private lemma pow_change {y b : SD π} (hy : y ∈ normalizer B) (hb : b ∈ B) (n : ℕ) :
    ∃ c ∈ B, (y * b)^n = y^n * c := by
  induction n with
  | zero => exact ⟨1,B.one_mem, by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,e⟩ := ih
    refine ⟨_, mul_mem ((mem_normalizer_iff''.mp hy c).mp hc) hb, ?_⟩
    rw [pow_succ,pow_succ,e]
    group

end Graph

def Good (χ : π.ker →* qbarˣ) (H : Subgroup E) : Prop :=
  ∃ B, Graph χ H B

/-- Hasse norm principle at cyclic degree p, relative to a family of
local subgroups. At a local subgroup only test if there's a lift d in
the relevant generator coset. -/
def NormLaw (π : E →* GQ) (p : ℕ) (Local : Subgroup E → Prop) : Prop :=
  ∀ (H : Subgroup E), IsOpen (H : Set E) → π.ker ≤ H →
    ∀ (g : E), g ∈ normalizer H → g^p ∈ H → g ∉ H →
    ∀ (r : qbarˣ), Fixes π H r → spin (π g) r = r →
    (∀ D, Local D → ∀ d ∈ D, g⁻¹ * d ∈ H →
      ∃ a, Fixes π (H ⊓ D) a ∧ nrm (π d) p a = r) →
    ∃ a, Fixes π H a ∧ nrm (π g) p a = r

variable [IsTopologicalGroup E] [CompactSpace E]

lemma Good.climb {p : ℕ} (hp : p.Prime) {Loc : Subgroup E → Prop} (law : NormLaw π p Loc)
    (hc : Continuous π) (hz : π.ker ≤ center E) (hf : ∀ k, Fixes π ⊤ (χ k))
    (loc : ∀ D, Loc D → IsClosed (D : Set E) ∧ Good χ D)
    (good : Good χ H) (ho : IsOpen (H : Set E)) (hb : π.ker ≤ H)
    {g : E} (hn : g ∈ normalizer H) (ht : g^p ∈ H) (hg : g ∉ H) :
    Good χ (zpowers g ⊔ H) := by
  obtain ⟨B,gb⟩ := good
  -- y over g normalizing B
  have hH : IsCompact (H : Set E) := (H.isClosed_of_isOpen ho).isCompact
  have := isCompact_iff_compactSpace.mp hH
  obtain ⟨y,ry,al⟩ := gb.align gb hc hz hf H g (fun t => (mem_normalizer_iff''.mp hn t).mp) le_rfl
  have hy : y ∈ normalizer B := by
    refine mem_normalizer_iff''.mpr fun x =>
      ⟨fun hx => (al _ (gb.right hx)).mpr hx, fun hx => (al _ ?_).mp hx⟩
    exact (mem_normalizer_iff''.mp hn _).mpr
      (by simpa only [map_mul,map_inv,ry] using gb.right hx)
  -- obstruction scalar
  obtain ⟨b,bb,rb⟩ := gb.above ht
  obtain ⟨r,hr⟩ := scalar_exists (y^p) b (by rw [map_pow,ry,rb])
  have rn : (inl r : SD π) ∈ normalizer B := by
    exact (mul_mem_cancel_right (le_normalizer bb)).mp (hr ▸ pow_mem hy p)
  have rf : Fixes π H r := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := gb.above ht
    exact gb.fixed_of_pair hx ((mem_normalizer_iff.mp rn _).mp hx)
  have rg : spin (π g) r = r := by
    have yb := (mem_normalizer_iff.mp hy _).mp bb
    have ybe := gb.inj yb bb (by rw [map_mul,map_mul,map_inv,ry,rb]; group)
    apply inl_injective (φ := spin.comp π)
    have e : y * (inl r * b) * y⁻¹ = inl r * b := by rw [←hr]; group
    rw [←mul_assoc,push,ry,mul_assoc _ y _,mul_assoc,ybe] at e
    exact mul_right_cancel e
  -- change y at each local test; local norm criterion applies
  obtain ⟨a,af,an⟩ := law H ho hb g hn ht hg r rf rg (by
    intro D hd d dd he
    obtain ⟨cd,C,gc⟩ := loc D hd
    obtain ⟨w,hw,rw'⟩ := gb.above he
    obtain ⟨c,hc',eq⟩ := Graph.pow_change hy hw p
    have e : d = rightHom (y * w) := by rw [map_mul,ry,rw']; group
    rw [e]
    refine gb.isLocal gc hc hz hf (hH.inter_right cd) (mul_mem hy (le_normalizer hw))
      (e ▸ dd) p ?_
    rw [eq,hr,mul_assoc,inv_mul_cancel_left]
    exact mul_mem bb hc')
  have ax (x : SD π) (hx : x ∈ B) : x * inl a = inl a * x := by
    rw [push, af _ (gb.right hx)]
  have az : (inl a : SD π) ∈ normalizer B := by
    refine mem_normalizer_iff.mpr fun x => ⟨fun hx => by rw [←ax x hx]; simpa, fun hx => ?_⟩
    have e := ax _ hx
    rw [inv_mul_cancel_right] at e
    exact (mul_left_cancel e).symm ▸ hx
  -- norm witness kills obstruction
  let z := inl (a⁻¹) * y
  have rz : rightHom z = g := by unfold z; rw [map_mul,rightHom_inl,ry,one_mul]
  have zn : z ∈ normalizer B := mul_mem (by rw [map_inv]; exact inv_mem az) hy
  have zp : z^p ∈ B := by
    unfold z
    rw [scalar_pow,ry,map_inv,an,hr,map_inv,inv_mul_cancel_left]
    exact bb
  rw [←rz]
  exact ⟨_,gb.adjoin hb ho hp zn zp (rz.symm ▸ hg)⟩

end OAI.NumberTheory.Transcendence.Arith.CentralLift
