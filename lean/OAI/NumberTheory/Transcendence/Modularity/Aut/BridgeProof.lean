module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeHecke
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeAPI
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke
import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeUnitary
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmUnitary
import OAI.NumberTheory.Transcendence.Geo.An.LinearPencil
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion


@[expose] public section
noncomputable section

open Module Filter
open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity

open MixedTate.Modular GLAd

namespace A

variable {k N m : ℕ} (V : Subrepresentation (rep k).ρ)

/-- The level occurs. -/
def Occurs (N : ℕ) : Prop := V.toSubmodule ⊓ fix k N ≠ ⊥

theorem occurs_iff : Occurs V N ↔ ∃ v ∈ V, v ∈ fix k N ∧ v ≠ 0 := by
  rw [Occurs,Submodule.ne_bot_iff]
  simp only [Submodule.mem_inf, and_assoc]; rfl

private theorem orthogonal {B} (hB : Petersson k B) (h : ¬ Occurs V N)
    {x y} (hx : x ∈ V) (hy : y ∈ fix k N) : B x y = 0 := by
  have hc := (co_K1 N).isCompact
  have hz : (rep k).avg (K1 N) x = 0 := by
    by_contra hn
    exact h ((occurs_iff V).mpr ⟨_,(smooth k).avg_mem_sub V hc hx,(rep k).avg_mem _ _,hn⟩)
  rw [← (smooth k).avg_of_mem hc hy,← (smooth k).avg_self_adjoint_of_inv B hc,
    hz,map_zero,LinearMap.zero_apply]
  intro g hg v w
  rw [hB.translate,detAbs_K (K1_le N hg)]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem new_min (V : Subrepresentation (rep (m+2)).ρ) [NeZero N]
    (h : ∀ M, M ∣ N → M < N → ¬ Occurs V M)
    {v} (hv : v ∈ V) (hv' : v ∈ fix (m+2) N) : Weight.IsNew m N (v.val 1) := by
  obtain ⟨B,hB⟩ := petersson_exists (m+2)
  apply (Weight.isNew_iff ((form v).isGlobal 1) (NeZero.pos N)).mpr
  intro M t hM hd f
  have hMN : M ∣ N := dvd_of_mul_right_dvd hd
  have : NeZero M := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hMN⟩
  have ht : 0 < (t:ℚ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hd) (NeZero.pos N)
  let r := Units.mk0 (t:ℚ) ht.ne'
  let g := d (Ifd.rat r)
  obtain ⟨w,hw,ew⟩ := classical_exists (k := m+2) f
  have e : ((rep _).ρ g w).val 1 = Weight.degenerate m t f := by
    rw [val_ρ,one_mul,show g = _ from (GLQr.ad_d r ht).symm,
      ← mul_one (GLQr.ad _),(form w).slash,ew,GLQr.adj_d]
    rfl
  have level : (rep _).ρ g w ∈ fix _ N := by
    refine (rep _).mem_Fixed.mpr fun x hx => ?_
    rw [← End.mul_apply,← map_mul]
    exact ρ_level hw _ _ (by rw [← mul_assoc]; exact degeneracy hd (u := r) rfl x hx)
  rw [← e, show Weight.wt m = ((m+2:ℕ):ℤ) from rfl,← hB.level hv' level,
    show v = (rep _).ρ g ((rep _).ρ g⁻¹ v) from by
      rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl,
    hB.translate,orthogonal V hB (h M hMN hM) (V.apply_mem_toSubmodule _ hv) hw,mul_zero]

variable [GLq.Hecke]

theorem joint [NeZero N] (h : Occurs V N) :
    ∃ v ∈ V, v ∈ fix k N ∧ v ≠ 0 ∧
      (∀ q, ∃ b : ℂ, op k N q v = b • v) ∧
      (∀ x, ∃ b : ℂ, (rep k).ρ (z x) v = b • v) := by
  let S := V.toSubmodule ⊓ fix k N
  have : Module.Finite ℂ (fix k N) := (adm k).finite _ (co_K1 N).isOpen
  have : Module.Finite ℂ S := Module.Finite.of_injective _
    (Submodule.inclusion_injective (show S ≤ fix k N from inf_le_right))
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr h
  let l := Sum.elim (op k N) (fun x => (rep k).ρ (z x))
  have stable (i) {v} (hv : v ∈ S) : l i v ∈ S := by
    cases i with
    | inl q =>
      exact ⟨local_mem _ (op_mem k N q) (fun _ => V.apply_mem_toSubmodule _ hv.1),
        op_level q hv.2⟩
    | inr x => exact ⟨V.apply_mem_toSubmodule _ hv.1,z_level hv.2 x⟩
  have hz (x : Ifd) (y : GLAd) : Commute ((rep k).ρ (z x)) ((rep k).ρ y) :=
    (show Commute _ _ from z_comm ..).map _
  have lc : ∀ i j, Commute (l i) (l j) := by
    rintro (q|x) (r|y)
    · obtain rfl|hne := eq_or_ne q r
      · exact Commute.refl _
      · exact commute_local_local _ hne (op_mem k N q) (op_mem k N r)
    · exact commute_local_of _ (op_mem k N q) fun _ => (hz y _).symm
    · exact (commute_local_of _ (op_mem k N r) (fun _ => (hz x _).symm)).symm
    · exact hz x _
  let l' (i) : End ℂ S := (l i).restrict (@stable i)
  obtain ⟨v,hne,hv⟩ := End.exists_joint_eigenvector l' (fun i j =>
    LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun (lc i j).eq w.val))
  have h' (i) : ∃ b : ℂ, l i v.val = b • v.val := by
    obtain ⟨b,hb⟩ := hv i
    exact ⟨b,congrArg Subtype.val hb⟩
  exact ⟨v.val,v.prop.1,v.prop.2,fun e => hne (Subtype.ext e),
    fun q => h' (.inl q),fun x => h' (.inr x)⟩

variable [NeZero N]

open Weight (wt)

omit [GLq.Hecke] in
def deAd (v : rep (m+2)) (hv : v ∈ fix _ N) : Weight.Forms m N :=
  ((form v).isGlobal _).bundle (one_inv v hv)

variable {v : rep (m+2)} {ε : DirichletCharacter ℂ N}

omit [GLq.Hecke] in
theorem c_coeff (hv : v ∈ fix _ N) (n : ℕ) :
    c n v = coeff (deAd v hv) n :=
  c_of v (deAd v hv) rfl n

theorem op_one (hv : v ∈ fix _ N) (he : Weight.HasCharacter m (v.val 1) ε) (q : Primes) :
    (op _ N q v).val 1 = Weight.op m ε q (v.val 1) := by
  have hf : Weight.HasCharacter m (deAd v hv) ε := he
  suffices h : deAd _ (op_level q hv) = hf.transform q from congrArg DFunLike.coe h
  refine Weight.coeff_ext (fun t _ => ?_)
  rw [hf.coeff_transform q.prop.pos,heckeCoeff_prime _ _ (Weight.neb_one ..) q.prop,
    ← c_coeff,c_op hv he,c_coeff hv,c_coeff hv]
  rfl

def Joint (N : ℕ) (v : rep k) : Prop :=
  ∀ q, ∃ b : ℂ, op k N q v = b • v

private theorem one_joint (hv : v ∈ fix _ N) (he : Weight.HasCharacter m (v.val 1) ε)
    (hj : Joint N v) (p : ℕ) (hp : p.Prime) :
    ∃ b : ℂ, Weight.op m ε p (v.val 1) = b • v.val 1 := by
  let q : Primes := ⟨p,hp⟩
  obtain ⟨b,hb⟩ := hj q
  exact ⟨b,(op_one hv he q).symm.trans (by rw [hb]; rfl)⟩

private theorem c_one_joint (hv : v ∈ fix _ N) (he : Weight.HasCharacter m (v.val 1) ε)
    (hj : Joint N v) (hne : v ≠ 0) : c (1:ℕ) v ≠ 0 := by
  choose! x hx using one_joint hv he hj
  rw [c_coeff hv]
  intro e
  apply hne
  refine c_ext hv (fix _ N).zero_mem (fun n => ?_)
  rw [map_zero]
  obtain rfl|hn := Nat.eq_zero_or_pos n
  · rw [Nat.cast_zero,c_zero]
  rw [c_coeff hv]
  exact Weight.vanishing (x := x) (b := Weight.neb m ε) e n hn fun p hp _ =>
    Weight.recurs_of_op (hasQ (deAd v hv)) hp _ (hx p hp)

private theorem normalized (V : Subrepresentation (rep (m+2)).ρ) (h : Occurs V N) :
    ∃ v ∈ V, v ∈ fix _ N ∧ c (1:ℕ) v = 1 ∧ Joint N v ∧
      ∃ ε : DirichletCharacter ℂ N, Weight.HasCharacter m (v.val 1) ε := by
  obtain ⟨v,hv,hv',hne,hj,hz⟩ := joint V h
  obtain ⟨ε,hε⟩ := character_exists hv' hne hz
  have he := (character_iff hv' ε).mpr hε
  let b := (c (1:ℕ) v)⁻¹
  refine ⟨b • v,V.toSubmodule.smul_mem b hv,(fix _ N).smul_mem b hv',?_,?_,ε,he.smul b⟩
  · rw [map_smul,smul_eq_mul]; exact inv_mul_cancel₀ (c_one_joint hv' he hj hne)
  · intro q
    obtain ⟨x,hx⟩ := hj q
    exact ⟨x,by rw [map_smul,hx,smul_comm]⟩

theorem extract (V : Subrepresentation (rep (m+2)).ρ) (h : Occurs V N) :
    ∃ f : NF m, f.level ∣ N ∧ f.vec ∈ V := by
  obtain ⟨M,⟨hd,hM⟩,hmin⟩ := wellFounded_lt.has_min {M | M ∣ N ∧ Occurs V M}
    ⟨N,dvd_rfl,h⟩
  have : NeZero M := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hd⟩
  obtain ⟨v,hv,hv',h1,hj,ε,he⟩ := normalized V hM
  rw [c_coeff hv'] at h1
  have hn := new_min V (fun K hd' hlt hK => hmin K ⟨hd'.trans hd,hK⟩ hlt) hv hv'
  let f : NF m := {
    level := M
    positive := NeZero.pos M
    form := deAd v hv'
    eps := ε
    normalized := h1
    diamond := he
    isNew := hn
    hecke := Weight.eigen_good (deAd v hv') he h1 hn (.of_forall (one_joint hv' he hj)) }
  refine ⟨f,hd,?_⟩
  rwa [show f.vec = v from fixed_ext (vec_fixed f) hv' (vec_one f)]

end A

theorem Bridge.assemblyStep [GLq.Hecke] : Bridge where
  adm := A.adm
  unitary k := by
    obtain ⟨B,hB⟩ := A.petersson_exists k
    exact ⟨B,hB.definite,hB.translate⟩
  ext := A.ext
  extend := A.extend
  principal := A.principal
  classical := A.classical_equiv
  W_detect := A.W_detect
  W_n := A.W_n
  Q_eq := A.Q_eq
  vec_one := A.vec_one
  vec_fixed := A.vec_fixed
  vec_K0 := A.vec_K0
  center := A.center
  W_vec := A.W_vec
  vec_T f := A.vec_T f
  vec_S f := A.vec_S f
  vec_U f := A.vec_U f
  extract V _ _ v hne hv h := A.extract V ((A.occurs_iff V).mpr ⟨v,hv,h,hne⟩)

end OAI.NumberTheory.Transcendence.Modularity
