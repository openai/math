module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeHecke
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeClassical
import OAI.NumberTheory.Transcendence.Modularity.Aut.Spectrum

/-!
# Extraction criterion on coefficients, via adelic vectors
-/

public section
noncomputable section

open Nat (Primes)
open Filter Module

namespace OAI.NumberTheory.Transcendence.Modularity.A

open MixedTate.Modular GLAd

variable [Bridge] {k N : ℕ} [NeZero N]

theorem c_eventually_zero {ι : Type*} {l : Filter ι} {v : ι → rep k}
    (hv : ∀ᶠ i in l, v i ∈ fix k N)
    (h : ∀ n : ℕ, ∀ᶠ i in l, c n (v i) = 0) :
    ∀ᶠ i in l, v i = 0 := by
  have : Module.Finite ℂ (fix k N) := (Bridge.adm k).finite _ (co_K1 N).isOpen
  obtain ⟨S,⟨hle,hv⟩,hmin⟩ :=
    (measure (fun S : Submodule ℂ (rep k) => finrank ℂ S)).wf.has_min
      {S | S ≤ fix k N ∧ ∀ᶠ i in l, v i ∈ S} ⟨_,le_rfl,hv⟩
  have : Module.Finite ℂ S := Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  filter_upwards [hv] with i hi
  refine c_ext (hle hi) (fix k N).zero_mem (fun n => ?_)
  let T := S ⊓ (c (k := k) n).ker
  have e := hmin T ⟨inf_le_left.trans hle,hv.and (h n)⟩
  have he : T = S := Submodule.eq_of_le_of_finrank_le inf_le_left (not_lt.mp e)
  rw [← he] at hi
  rw [map_zero]
  exact hi.2

omit [Bridge] in
theorem primes_eventually (P : ℕ → Prop) :
    (∀ᶠ q : Primes in cofinite, P q.val) ↔ ∀ᶠ p : ℕ in atTop, p.Prime → P p := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    refine (h.image (·.val)).subset ?_
    simp only [Set.subset_def,Set.mem_ofPred_eq,not_forall]
    rintro p ⟨hp,h⟩
    exact ⟨⟨p,hp⟩,h,rfl⟩
  · intro h
    exact (h.preimage (f := fun q : Primes => q.val) Subtype.val_injective.injOn).subset
      (fun q h h' => h (h' q.prop))

omit [Bridge] in
private theorem often_ndvd {n : ℕ} (h : 0 < n) :
    ∀ᶠ q : Primes in cofinite, ¬ q.val ∣ n := by
  apply (primes_eventually (fun p => ¬ p ∣ n)).mpr
  filter_upwards [eventually_gt_atTop n] with p hp _ hd using hp.not_ge (Nat.le_of_dvd h hd)

theorem eventual_ops [GLq.Hecke] {v : rep k} (hv : v ∈ fix k N) {a b : ℕ → ℂ}
    (h : Weight.GoodEigen a b (fun n => c n v)) :
    ∀ᶠ q : Primes in cofinite,
      opT (rep k) q v = a q.val • v ∧ opS (rep k) q v = (b q.val / q) • v := by
  have recu := (primes_eventually _).mpr h
  simp only [Weight.Recurs] at recu
  have T : ∀ᶠ q : Primes in cofinite, opT (rep k) q v - a q.val • v = 0 := by
    apply c_eventually_zero (N := N)
    · filter_upwards [often_ndvd (NeZero.pos N)] with q hq
      have hl := op_level q hv
      rw [op,ite_eq_right hq] at hl
      exact (fix k N).sub_mem hl ((fix k N).smul_mem _ hv)
    · intro n
      obtain rfl|hn := Nat.eq_zero_or_pos n
      · exact .of_forall fun _ => by rw [Nat.cast_zero,c_zero]
      filter_upwards [recu,often_ndvd hn] with q hq hd
      rw [map_sub,map_smul,c_T hv,hq n,ite_eq_right hd,ite_eq_right hd,
        mul_zero,mul_zero,sub_zero,add_zero,smul_eq_mul,sub_self]
  filter_upwards [T,recu] with q hT hq
  rw [sub_eq_zero] at hT
  refine ⟨hT,c_ext (opS_mem q hv) ((fix k N).smul_mem _ hv) (fun n => ?_)⟩
  have e := c_T hv q (q.val*n)
  rw [hT,map_smul,smul_eq_mul,hq (q.val*n),ite_eq_left (dvd_mul_right ..),ite_eq_left (dvd_mul_right ..),
    Nat.mul_div_cancel_left _ q.prop.pos,sub_add_eq_add_sub] at e
  rw [map_smul,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast q.prop.ne_zero),
    mul_comm]
  exact (add_left_cancel ((eq_sub_iff_add_eq).mp e)).symm

end OAI.NumberTheory.Transcendence.Modularity.A

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight

open Modularity GLAd

theorem Extraction.assemblyStep [Bridge] [GLq.Hecke] : Extraction := by
  intro m N _ f hf a b h
  obtain ⟨v,hv,e⟩ := A.classical_exists (k := m+2) f
  have hne : v ≠ 0 := by
    rintro rfl
    exact hf (DFunLike.coe_injective e.symm)
  let V := eventualEig (Bridge.adm (m+2)).smooth (fun q => a q.val) (fun q => b q.val / q)
  have hV : v ∈ V := by
    apply (mem_eventualEig ..).mpr
    apply A.eventual_ops hv
    rwa [show (fun n : ℕ => A.c n v) = coeff f from funext (A.c_of v f e)]
  obtain ⟨g,hd,hg⟩ := Bridge.extract V N v hne hV hv
  refine ⟨g,hd,(A.primes_eventually _).mp ?_⟩
  filter_upwards [(mem_eventualEig ..).mp hg,g.good_cofinite] with q he hq
  have hz := Spectrum.vec_ne g
  constructor
  · exact smul_left_injective ℂ hz ((Bridge.vec_T g q hq).symm.trans he.1)
  · have hs : g.S q = b q.val / q :=
      smul_left_injective ℂ hz ((Bridge.vec_S g q hq).symm.trans he.2)
    rw [neb,pow_succ',mul_assoc,← Newform.S,hs,mul_div_cancel₀ _ (by exact_mod_cast q.prop.ne_zero)]

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
