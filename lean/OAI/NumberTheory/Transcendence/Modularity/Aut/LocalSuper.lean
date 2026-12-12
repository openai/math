module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalProbe
import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalClassification
import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalGelfand
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmExtract
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# A detecting type in the supercuspidal case
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

namespace SuperTest

variable {q : Primes} {π : Rep.{0} ℂ (GLq q)}

open Function

theorem compact_piece {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {P : Rep.{0} ℂ G} (h : P.IsSmooth) {v : P} (hv : v ≠ 0)
    (V : Submodule ℂ P) (horb : ∀ g, P.ρ g v ∈ V) :
    ∃ (τ : Rep.{0} ℂ G) (i : τ.Hom' P), τ.IsAI ∧ Module.Finite ℂ τ ∧ Injective i ∧
      ∀ w, i w ∈ V := by
  let C := P.cyclic v
  have : Nontrivial C.rep := ⟨⟨⟨_,P.mem_cyclic v⟩,0, fun e => hv (congrArg C.subtype e)⟩⟩
  obtain ⟨W,hW⟩ := (h.sub C).ss.exists_sub
  have : Module.Finite ℂ C.rep := h.finite_cyclic v
  have : Module.Finite ℂ W.rep :=
    Module.Finite.of_injective W.subtype.toLinearMap W.subtype_injective
  have hCV : C.toSubmodule ≤ V := by
    rw [Rep.cyclic_toSubmodule, Submodule.span_le]
    rintro _ ⟨g,rfl⟩; exact horb g
  exact ⟨_, C.subtype.comp' W.subtype, ⟨⟨(h.sub C).sub W,fun _ _ => inferInstance⟩,hW⟩,
    this, C.subtype_injective.comp W.subtype_injective, fun w => hCV w.val.prop⟩

abbrev Y (π : Rep.{0} ℂ (GLq q)) (m) :=
  π.Fixed (Kp q m ⊓ Matrix.GeneralLinearGroup.det.ker)

def nf (π : Rep.{0} ℂ (GLq q)) (i : ℤ) : Submodule ℂ π where
  carrier := {v | NFix π i v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hx hy t ht := by rw [map_add, hx t ht, hy t ht]
  smul_mem' _ _ hx t ht := by rw [map_smul, hx t ht]

variable {v : π} {m : ℕ}

theorem stable {k} (hk : k ∈ K q) (hv : v ∈ Y π m) : π.ρ k v ∈ Y π m := by
  refine act_fixed ?_ hv
  intro g hg
  refine ⟨(Subgroup.mem_normalizer_iff''.mp (Kp_normal q m hk) _).mp hg.1, ?_⟩
  change (k⁻¹*g*k).det = 1
  rw [map_mul,map_mul,map_inv,show g.det = 1 from hg.2,mul_one,inv_mul_cancel]

theorem lower (hv : v ∈ Y π m) : LFix π m v :=
  fun x hx => (π.mem_Fixed).mp hv _ ⟨by simpa [mem_disk] using hx,by simp⟩

theorem upper (hv : v ∈ Y π m) : NFix π m v :=
  fun x hx => (π.mem_Fixed).mp hv _ ⟨by simpa [mem_disk] using hx,by simp⟩

/-- Least *positive* special-linear level. -/
structure First (π : Rep.{0} ℂ (GLq q)) (m : ℕ) : Prop where
  pos : 0 < m
  occurs : Y π m ≠ ⊥
  minimal (t : ℕ) (ht : 0 < t) (lt : t < m) : Y π t = ⊥

theorem first_exists (h : π.IsAI) : ∃ m, First π m := by
  classical
  have := h.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0:π)
  obtain ⟨m,hm,hvm⟩ := exists_Kp_level h.smooth v
  have hn : ∃ m, 0 < m ∧ Y π m ≠ ⊥ :=
    ⟨m,hm, fun e => hv ((Submodule.mem_bot _).mp (e ▸ (show v ∈ Y π m from
      π.Fixed_anti inf_le_left hvm)))⟩
  exact ⟨_, (Nat.find_spec hn).1, (Nat.find_spec hn).2, fun t ht lt =>
    not_not.mp fun h => Nat.find_min hn lt ⟨ht,h⟩⟩

/-- Witness for failure of upper-unipotent gap, in character-anticharacter form. -/
structure Candidate (π : Rep.{0} ℂ (GLq q)) (m i : ℕ) where
  small : i ≤ m - 2
  v : π
  ne : v ≠ 0
  mem : v ∈ Y π m
  fixed : NFix π i v
  x : XI q
  y : XI q
  ha : ∀ u : ℚ_[q]ˣ, ‖u.val‖ = 1 → π.ρ (a q u) v = byUnit q x u • v
  central : ∀ u : ℚ_[q]ˣ, ‖u.val‖ = 1 → ∀ w,
    π.ρ (z q u) w = (byUnit q x u * byUnit q y u) • w

theorem candidate_exists (h : π.IsAI) {i : ℕ} (hi : i ≤ m - 2)
    (hv : v ∈ Y π m) (hn : NFix π i v) (hne : v ≠ 0) :
    Nonempty (Candidate π m i) := by
  let a' := (a q).comp (uq q)
  have ca : Continuous a' := by change Continuous (fun x => a q (uq q x)); fun_prop
  obtain ⟨τ,f,hτ,-,inj,hf⟩ := compact_piece (h.smooth.pull ca) hne (Y π m ⊓ nf π i)
    fun u => ⟨stable ((a_mem_K ..).mpr (norm_uq ..)) hv,
      hn.a (uq q u) (by simp)⟩
  obtain ⟨x,lx,hx⟩ := hτ.character_of_center (i := .id _) continuous_id
    (fun _ => Subgroup.mem_center_iff.mpr fun _ => mul_comm ..)
  have := hτ.nontrivial
  obtain ⟨w,hw⟩ := exists_ne (0:τ)
  obtain ⟨χ,hc,-⟩ := central_exists h
  let η : XI q := ⟨x,lx⟩
  refine ⟨hi,f w,(map_ne_zero_iff _ inj).mpr hw,(hf w).1,(hf w).2,η,iner q χ / η,?_,?_⟩
  · intro u hu
    obtain ⟨s,rfl⟩ := (uq_range ..).mpr hu
    rw [byUnit_apply,up_uq]
    exact (f.map_ρ s w).symm.trans ((congrArg f (hx s w)).trans (map_smul f _ _))
  · intro u hu w
    rw [hc u,map_div,SmChar.div_apply,ProbeDepth.byUnit_iner _ hu, mul_div_cancel₀ _ (by simp)]

namespace Candidate

variable {i : ℕ} (c : Candidate π m i)

theorem hd_aux (u : ℚ_[q]ˣ) (hu : ‖u.val‖ = 1) {w}
    (hw : π.ρ (a q u) w = byUnit q c.x u • w) :
    π.ρ (d q u) w = byUnit q c.y u • w := by
  have he := c.central u hu w
  rw [← G2.a_d,G2.a_d_comm,act_mul,hw,map_smul,mul_smul] at he
  exact (smul_right_inj (by simp)).mp he

theorem hd (u : ℚ_[q]ˣ) (hu : ‖u.val‖ = 1) :
    π.ρ (d q u) c.v = byUnit q c.y u • c.v :=
  c.hd_aux u hu (c.ha u hu)

theorem depth (hf : First π m) : ProbeDepth c.x c.y m := by
  refine ⟨hf.pos, ?_, ?_⟩
  · intro u hu hus
    apply (smul_left_inj c.ne).mp
    rw [← c.ha _ hu, ← c.hd _ hu]
    have he := (π.mem_Fixed).mp c.mem ((d q u)⁻¹ * a q u)
      ⟨(Kp q m).mul_mem (inv_mem ((d_mem_Kp ..).mpr ⟨hu,hus⟩)) ((a_mem_Kp ..).mpr ⟨hu,hus⟩), by simp⟩
    exact (by rw [← act_mul, mul_inv_cancel_left] : π.ρ (a q u) c.v =
      π.ρ (d q u) (π.ρ ((d q u)⁻¹ * a q u) c.v)).trans (congrArg _ he)
  · intro hm
    by_contra! h
    let w := π.ρ (a q (πq q)) c.v
    have hn : NFix π (↑(m-1 : ℕ)) w := c.fixed.a _ (by rw [ordq_πq]; have := c.small; omega)
    have hl : LFix π (↑(m-1 : ℕ)) w := (lower c.mem).a _ (by rw [ordq_πq]; omega)
    have hpos : 0 < m-1 := by omega
    have hw : w ∈ Y π (m-1) := by
      rw [Y, π.mem_Fixed]
      rintro g ⟨hg,hd⟩
      change g.det = 1 at hd
      obtain ⟨s,t,u,z,hs,ht,hu,hz,hu',-,rfl⟩ := gauss_Kp q g hpos hg
      simp only [map_mul,G2.det_a,G2.det_d,G2.det_n,G2.det_l,one_mul,mul_one] at hd
      have he : π.ρ (a q u) (π.ρ (d q z) w) = w := by
        have comm : a q u * a q (πq q) = a q (πq q) * a q u := by rw [← map_mul,mul_comm,map_mul]
        unfold w
        rw [← act_mul π (d q z), ← G2.a_d_comm, act_mul, ← act_mul, comm, act_mul,
            c.hd _ hz,map_smul,c.ha _ hu,h u hu hu',smul_smul,mul_comm, ← map_mul,hd,map_one,one_smul]
      rw [act_mul, hl t (by simpa [mem_disk]), act_mul, act_mul, he, hn s (by simpa [mem_disk])]
    rw [hf.minimal _ hpos (by omega), Submodule.mem_bot] at hw
    apply c.ne
    simpa [w, ← act_mul] using congrArg (π.ρ (a q (πq q))⁻¹) hw

theorem ratio_surjective (hf : First π m) (hm : 1 < m) {ζ : ℂ} (hz : ζ ^ (q : ℕ) = 1) :
    ∃ u : ℚ_[q]ˣ, ‖u.val‖ = 1 ∧ u.val - 1 ∈ disk q (↑(m - 1 : ℕ)) ∧
      byUnit q c.y u = ζ * byUnit q c.x u := by
  obtain ⟨t,ht,ht',hne⟩ := (c.depth hf).sharp hm
  have hpow (k : ℕ) : ‖(t ^ k).val‖ = 1 ∧ (t ^ k).val - 1 ∈ disk q (↑(m-1 : ℕ)) := by
    rw [mem_disk,zpow_natCast, ← a_mem_Kp,map_pow]
    exact pow_mem ((a_mem_Kp ..).mpr ⟨ht,ht'⟩) _
  have htp : (t ^ (q:ℕ)).val - 1 ∈ disk q m := by
    rw [Units.val_pow_eq_pow_val,← geom_sum_mul]
    have hs := (disk q 1).sum_mem (t := Finset.range q.val)
      (f := fun i => t.val^i-1) fun i _ => anti_disk q (by omega) (hpow i).2
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const,Finset.card_range,nsmul_one] at hs
    have hs' := (disk q 1).add_mem hs (by simpa using gen_disk q 1)
    rw [sub_add_cancel] at hs'
    exact mul_disk hs' ((mem_disk q (↑(m - 1 : ℕ)) _).mpr (by rwa [zpow_natCast])) (by omega)
  rw [mem_disk,zpow_natCast] at htp
  have ho : IsPrimitiveRoot (byUnit q c.y t / byUnit q c.x t) q := by
    rw [IsPrimitiveRoot.iff_orderOf]
    apply orderOf_eq_prime
    · rw [div_pow,← map_pow,← map_pow,(c.depth hf).eq _ (hpow _).1 htp,div_self (by simp)]
    · rw [Ne,div_eq_one_iff_eq (by simp)]
      exact hne.symm
  obtain ⟨k,_,hk⟩ := ho.eq_pow_of_pow_eq_one hz
  refine ⟨_,(hpow k).1,(hpow k).2,(div_eq_iff (by simp)).mp ?_⟩
  rwa [map_pow,map_pow,← div_pow]

theorem nav_a (h : π.IsSmooth) (hi : 0 < i)
    (u : ℚ_[q]ˣ) (hu : ‖u.val‖ = 1) (hu' : u.val - 1 ∈ disk q (↑(m-1 : ℕ))) (z) :
    let w := nav π z (i-1) c.v
    π.ρ (a q u) w = byUnit q c.x u • w := by
  intro w
  change w ∈ LinearMap.eqLocus (π.ρ (a q u)) (byUnit q c.x u • LinearMap.id)
  apply nav_mem h
  intro s hs
  change π.ρ (a q u) _ = byUnit q c.x u • π.ρ (n q s) c.v
  have ht := c.fixed _ (mul_disk hu' hs (by have := c.small; omega))
  rw [← act_mul, G2.a_n, act_mul,c.ha _ hu,map_smul,
      show u.val*s = s + (u.val - 1)*s by ring,
      AddChar.map_add_eq_mul,act_mul,ht]

include c in
/-- Lowering. Project under the next upper layer and conjugate away
the resulting eigenvalue by an appropriate lower element, using that
the ratio has full conductor. -/
theorem step (h : π.IsSmooth) (hf : First π m) (hi : 0 < i) :
    ∃ v ∈ Y π m, NFix π (i-1) v ∧ v ≠ 0 := by
  obtain ⟨z,hz⟩ := exists_coin h c.ne
  have small := c.small
  let s := (q : ℚ_[q]) ^ ((i:ℤ)-1)
  let w := nav π z (i-1) c.v
  have hs : ‖s‖ = r q ^ ((i:ℤ)-1) := by rw [norm_zpow,norm_q]
  have hsp : 0 < ‖s‖ := hs ▸ zpow_pos (r_pos _) _
  have hw : w ∈ Y π m :=
    nav_mem h _ (fun _ hx => stable ((n_mem_K ..).mpr
      ((mem_disk_zero ..).mp (anti_disk q (by omega) hx))) c.mem) _
  have he : π.ρ (n q s) w = ψ q (z*s) • w := n_nav π z (gen_disk ..) _
  have hzp : ψ q (z*s) ^ (q : ℕ) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,mul_left_comm]
    apply (smul_left_inj hz).mp
    rw [← coin_n, c.fixed, one_smul]
    exact mul_disk (by simpa using gen_disk q 1) (gen_disk q ((i:ℤ)-1)) (by omega)
  obtain ⟨u,hu,hu',hr⟩ := c.ratio_surjective hf (by omega) hzp
  have ha := c.nav_a h hi u hu hu' z
  have hd := c.hd_aux _ hu ha
  let t := (u.val-1) / s
  have ht : t ∈ disk q (m-i) := by
    rw [mem_disk,norm_div,div_le_iff₀ hsp,hs, ← zpow_add₀ (r_pos q).ne',
        show (m:ℤ)-i+(i-1) = ↑(m-1:ℕ) by omega]
    exact (mem_disk ..).mp hu'
  have ht' : t - t/u.val ∈ disk q m := by
    rw [show t - t/u.val = (u.val-1) * t/u.val by field_simp,
      mem_disk,norm_div,hu,div_one, ← mem_disk]
    exact mul_disk hu' ht (by omega)
  have hl : π.ρ (l q t) w = π.ρ (l q (t/u.val)) w := by
    conv => rhs; rw [← lower hw _ ht', ← act_mul, ← AddChar.map_add_eq_mul, add_sub_cancel]
  refine ⟨π.ρ (l q t) w, stable ((l_mem_K ..).mpr
    ((mem_disk_zero ..).mp (anti_disk q (by omega) ht))) hw, ?_, ?_⟩
  · have cn : Continuous (n q).toMonoidHom :=
      show Continuous (n q) from by fun_prop
    suffices hp : π.ρ (l q t) w ∈ (π.pull (n q).toMonoidHom).Fixed (nDisk q (i-1)) from
      fun x hx => (Rep.mem_Fixed _).mp hp (Multiplicative.ofAdd x) hx
    apply (fixed_disk_iff _ (h.pull cn) hs _).mpr
    change π.ρ (n q s) _ = _
    apply (smul_right_inj ((byUnit q c.y).ne_zero u)).mp
    rw [← map_smul, ← map_smul, ← hd, ← act_mul, ← act_mul,
      exchange s t u (mul_div_cancel₀ _ (norm_pos_iff.mp hsp)),
      act_mul,he,act_mul,map_smul,ha,smul_smul,← hr,map_smul,hd,map_smul,hl]
  · intro h0
    have hw0 := congrArg (π.ρ (l q t)⁻¹) h0
    rw [← act_mul,inv_mul_cancel,act_one,map_zero] at hw0
    exact hz ((coin_nav h z (i-1) _).symm.trans ((congrArg _ hw0).trans (map_zero _)))

end Candidate

/-- Upper-unipotent gap in the least positive SL level. -/
theorem gap (h : π.IsAI) (p : Super π) (hf : First π m)
    {i : ℕ} (hi : i ≤ m - 2) (hv : v ∈ Y π m) (hn : NFix π i v) : v = 0 := by
  by_contra hne
  obtain ⟨c⟩ := candidate_exists h hi hv hn hne
  clear hv hn hne
  induction i with
  | zero =>
    have hp := c.depth hf
    exact c.ne (hp.super h p (hp.mem (by simpa using c.fixed) (lower c.mem) c.ha c.hd))
  | succ i ih =>
    obtain ⟨w,hw,hwn,hwne⟩ := c.step h.smooth hf (by omega)
    rw [Nat.cast_succ, add_sub_cancel_right] at hwn
    have hi' : i ≤ m - 2 := by omega
    exact ih hi' (candidate_exists h hi' hw hwn hwne).some

theorem ksup (h : Generic π) (p : Super π) :
    ∃ v : π, v ≠ 0 ∧ ∀ k : K q, ∃ m : ℕ, m ≠ 0 ∧
      ∑ i ∈ Finset.range m, π.ρ (n q 1 ^ i) (π.ρ k v) = 0 := by
  obtain ⟨m,hf⟩ := first_exists h.ai
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf.occurs
  refine ⟨v,hne, fun k => ⟨q.val ^ m, pow_ne_zero _ q.prop.ne_zero, ?_⟩⟩
  have hw := stable k.prop hv
  simp_rw [← AddChar.map_nsmul_eq_pow]
  rw [sum_nav_zero h.smooth (s := 0) (by simp) _ _ (upper hw _ (by
    rw [nsmul_one,Nat.cast_pow]
    simpa using gen_disk q (m : ℤ)))]
  rw [gap h.ai p hf (i := 0) (by omega) _ (nav0_fix π 0 _), smul_zero]
  exact nav_mem h.smooth _ (fun x hx => stable (by simpa using hx) hw) _

/-! ## Separation by coefficients

Two disjoint pairs of irreducibles cannot give the same nonzero
projected coefficient. We give the short density argument needed
here (repetitions within each pair allowed).
-/

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P P' Q Q' : Rep.{0} ℂ G}

theorem separate (h : P.IsAI) (k : Q.IsAI) (hne : ¬P.IsEquiv Q) (x : P) (y : Q) :
    ∃ a, P.ρ.asAlgebraHom a x = x ∧ Q.ρ.asAlgebraHom a y = 0 := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx,map_zero (P.ρ.asAlgebraHom 0)], by rw [map_zero,LinearMap.zero_apply]⟩
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  obtain ⟨a,ha,hb⟩ := h.extract_density_two h.ss ℓ k.ss x (Submodule.span ℂ {x}) (Submodule.span ℂ {y})
  refine ⟨a,(ha x (Submodule.subset_span rfl)).trans ?_, (hb y (Submodule.subset_span rfl)).trans ?_⟩
  · have he : (P.extract P ℓ x) x = ℓ x • x := h.extract_apply_apply h.ss ℓ (.id _) x x
    rw [he,hℓ,one_smul]
  · rw [h.irred.eq_zero k.irred hne (P.extract Q ℓ y)]
    rfl

theorem separate_two (h : P.IsAI) (k : Q.IsAI) (k' : Q'.IsAI)
    (hne : ¬P.IsEquiv Q) (hne' : ¬P.IsEquiv Q')
    (x : P) (y : Q) (z : Q') :
    ∃ a, P.ρ.asAlgebraHom a x = x ∧ Q.ρ.asAlgebraHom a y = 0 ∧ Q'.ρ.asAlgebraHom a z = 0 := by
  obtain ⟨a,ha,ha'⟩ := separate h k hne x y
  obtain ⟨b,hb,hb'⟩ := separate h k' hne' x (Q'.ρ.asAlgebraHom a z)
  exact ⟨b*a, by rw [map_mul,Module.End.mul_apply,ha,hb],
    by rw [map_mul,Module.End.mul_apply,ha',map_zero],
    by rw [map_mul,Module.End.mul_apply,hb']⟩

theorem coefficient_zero
    (h : P.IsAI) (h' : P'.IsAI) (k : Q.IsAI) (k' : Q'.IsAI)
    (hne : ¬P.IsEquiv Q) (hne' : ¬P.IsEquiv Q')
    (hn : ¬P'.IsEquiv Q) (hn' : ¬P'.IsEquiv Q')
    {V : Type} [AddCommGroup V] [Module ℂ V] (x : P) (x' : P') (y : Q) (z : Q')
    (A : P →ₗ[ℂ] V) (B : P' →ₗ[ℂ] V) (C : Q →ₗ[ℂ] V) (D : Q' →ₗ[ℂ] V)
    (e : ∀ g, A (P.ρ g x) + B (P'.ρ g x') = C (Q.ρ g y) + D (Q'.ρ g z)) :
    A x + B x' = 0 := by
  have he a : A (P.ρ.asAlgebraHom a x) + B (P'.ρ.asAlgebraHom a x') =
      C (Q.ρ.asAlgebraHom a y) + D (Q'.ρ.asAlgebraHom a z) := by
    induction a using MonoidAlgebra.induction_on with
    | of g => simpa only [Representation.asAlgebraHom_of] using e g
    | add a b ha hb =>
      simp only [map_add,LinearMap.add_apply]
      rw [add_add_add_comm,ha,hb,add_add_add_comm]
    | smul c a ha => simp only [map_smul,LinearMap.smul_apply, ← smul_add,ha]
  obtain ⟨a,ha,hay,haz⟩ := separate_two h k k' hne hne' x y z
  obtain ⟨b,hb,hby,hbz⟩ := separate_two h' k k' hn hn' (x' - P'.ρ.asAlgebraHom a x') y z
  specialize he (a + b * (1-a))
  simp only [map_add,map_mul,map_sub,map_one,LinearMap.add_apply,Module.End.mul_apply,
    LinearMap.sub_apply,Module.End.one_apply,ha,hay,haz,hby,hbz,hb,
    sub_zero,sub_self,map_zero,add_zero] at he
  rwa [add_sub_cancel] at he

end

def shell (s : ℤ) (k : K q) (j : ℕ) (l : K q) : GLq q :=
  z q (πq q ^ s) * k.val * a q ((πq q ^ j)⁻¹) * l.val

theorem exists_shell (g : GLq q) : ∃ s k j l, g = shell s k j l := by
  obtain ⟨l,hl,k,hk,j,t,e⟩ := cartan q g⁻¹
  let u := uq q (up q t)
  have hu : z q u ∈ K q := (z_mem_K ..).mpr (norm_uq ..)
  refine ⟨-(ordq q t), ⟨(z q u)⁻¹ * k⁻¹,mul_mem (inv_mem hu) (inv_mem hk)⟩,
    j, ⟨l⁻¹,inv_mem hl⟩, ?_⟩
  unfold shell
  rw [← inv_inv g,e,mul_inv_rev,mul_inv_rev,mul_inv_rev,zpow_neg,map_inv,map_inv]
  have et : z q u * z q (πq q ^ ordq q t) = z q t := by rw [← map_mul,uq_up_mul]
  conv => lhs; rw [← et,mul_inv_rev]
  simp [mul_assoc]

section

variable {τ : Rep.{0} ℂ (K q)}

def Upper (τ : Rep.{0} ℂ (K q)) (r : ℕ) (x : τ) : Prop :=
  ∀ s ∈ disk q r, ∀ hs, τ.ρ ⟨n q s,hs⟩ x = x

theorem int_n (r : ℕ) {s} (hs : s ∈ disk q r) : n q s ∈ K q :=
  (n_mem_K ..).mpr ((mem_disk_zero ..).mp (anti_disk q (by omega) hs))

structure Profile (τ : Rep.{0} ℂ (K q)) (m : ℕ) : Prop where
  fixed : ∀ x, Upper τ m x
  zero : ∀ x, Upper τ (m-2) x → x = 0

theorem upper_iff (f : τ.Hom' (π.res' (K q))) (hf : Injective f) (x) (r) :
    Upper τ r x ↔ NFix π r (f x) := by
  constructor
  · exact fun h s hs => (f.map_ρ ⟨_,int_n r hs⟩ x).symm.trans (congrArg _ (h s hs _))
  · exact fun h s hs hs' => hf ((f.map_ρ ⟨_,hs'⟩ x).trans (h s hs))

variable (f : τ.Hom' (π.res' (K q))) (p : (π.res' (K q)).Hom' τ)

def compress (k : K q) (j : ℕ) (l : K q) (x : τ) : τ :=
  τ.ρ k (p (π.ρ (a q ((πq q ^ j)⁻¹)) (f (τ.ρ l x))))

theorem far (hf : Injective f) (h : Profile τ m) k {j} (hj : 2 ≤ j) l x :
    compress f p k j l x = 0 := by
  have hn := (upper_iff f hf _ _).mp (h.fixed (τ.ρ l x))
  have hn' := hn.a ((πq q ^ j)⁻¹) (t := ↑(m-2 : ℕ)) (by simp; omega)
  unfold compress
  refine (congrArg _ (h.zero _ ?_)).trans (map_zero _)
  exact fun s hs hs' => (p.map_ρ ⟨_,hs'⟩ _).symm.trans (congrArg _ (hn' s hs))

theorem coefficient {α} (hc : IsCentral π α) {b : ℂ} (hb : b ≠ 0)
    (hroot : b^2 * α (πq q) = 1) s k j l x :
    p ((twist π (byFrob q b hb)).ρ (shell s k j l) (f x)) =
      (b ^ j)⁻¹ • compress f p k j l x := by
  let μ := byFrob q b hb
  have hone : (μ ^ 2 * α) (πq q) = 1 := by simpa [μ]
  have honK (g : K q) (v) : (twist π μ).ρ g v = π.ρ g v := by
    have hu := (ordq_zero ..).mpr ((mem_K ..).mp g.prop).2
    rw [twist_ρ, LinearMap.smul_apply,byFrob_apply, hu,zpow_zero,one_smul]
  change p ((twist π μ).ρ _ _) = _
  rw [shell,act_mul,act_mul,act_mul,hc.twist μ, map_zpow,hone,one_zpow,one_smul,honK k,honK l]
  have ef : π.ρ l (f x) = f (τ.ρ l x) := (f.map_ρ _ _).symm
  have ep v : p (π.ρ k v) = τ.ρ k (p v) := p.map_ρ _ _
  rw [ef,twist_ρ, G2.det_a,LinearMap.smul_apply,byFrob_apply,ordq_inv,ordq_pow,ordq_πq,mul_one,
      zpow_neg,zpow_natCast,map_smul,map_smul,ep]
  rfl

/-- Sum of coefficients across the two unramified twists with
central value one at the uniformizer. The distance-one shell cancels
and farther shells vanish by the gap, giving a universal answer. -/
theorem coefficient_pair (h : Generic π) (hf : Injective f) (hp : LeftInverse p f)
    (hτ : Profile τ m) :
    ∃ μ ν : X q, iner q μ = 1 ∧ iner q ν = 1 ∧ ∀ s k j l x,
      p ((twist π μ).ρ (shell s k j l) (f x)) + p ((twist π ν).ρ (shell s k j l) (f x)) =
        if j = 0 then τ.ρ k (τ.ρ l x) + τ.ρ k (τ.ρ l x) else 0 := by
  obtain ⟨α,hc,-⟩ := central_exists h.ai
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (α (πq q))⁻¹ (show 0 < 2 by decide)
  have hb' : b ≠ 0 := by rintro rfl; symm at hb; simp at hb
  have he : b^2 * α (πq q) = 1 := by rw [hb,inv_mul_cancel₀ (by simp)]
  refine ⟨byFrob q b hb', byFrob q (-b) (neg_ne_zero.mpr hb'),
    iner_byFrob .., iner_byFrob .., fun s k j l x => ?_⟩
  rw [coefficient f p hc _ he,coefficient f p hc _ (by rwa [neg_sq])]
  match j with
  | 0 => rw [compress,pow_zero,pow_zero,pow_zero,inv_one,inv_one,map_one,act_one,hp]; simp
  | 1 => simp
  | n+2 => rw [far f p hf hτ k (by omega)]; simp

theorem unique (h : Generic π) (hf : Injective f)
    {σ : Rep.{0} ℂ (GLq q)} (k : Generic σ) (g : τ.Hom' (σ.res' (K q))) (hg : Injective g)
    (hτ : Profile τ m) [Nontrivial τ] :
    URTwist π σ := by
  obtain ⟨p,hp⟩ := (h.smooth.ss_res (co_K q).isCompact).retract f hf
  obtain ⟨r,hr⟩ := (k.smooth.ss_res (co_K q).isCompact).retract g hg
  obtain ⟨a,b,ha,hb,H⟩ := coefficient_pair f p h hf hp hτ
  obtain ⟨c,d,hc,hd,L⟩ := coefficient_pair g r k hg hr hτ
  obtain ⟨x,hx⟩ := exists_ne (0:τ)
  by_contra hn
  have nd (u v) (hu : iner q u = 1) (hv : iner q v = 1)
      (he : (twist π u).IsEquiv (twist σ v)) : False :=
    hn (URTwist.trans (σ := twist σ v) ⟨u,hu,he.symm⟩
      (URTwist.symm ⟨v,hv,by rfl⟩))
  have e : p (f x) + p (f x) = 0 :=
    coefficient_zero (h.twist a).ai (h.twist b).ai (k.twist c).ai (k.twist d).ai
      (nd _ _ ha hc) (nd _ _ ha hd) (nd _ _ hb hc) (nd _ _ hb hd)
      (f x) (f x) (g x) (g x) p.toLinearMap p.toLinearMap r.toLinearMap r.toLinearMap fun g₀ => by
        obtain ⟨s,i,j,l,rfl⟩ := exists_shell g₀
        exact (H ..).trans (L ..).symm
  rw [hp, ← two_smul ℂ] at e
  exact smul_ne_zero (by norm_num) hx e

end

section MatrixTest

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} (hH : H.IsCO) {τ : Rep.{0} ℂ H} (hs : τ.IsSmooth) [Module.Finite ℂ τ]

include hH hs

def matrixTest : Test ℂ G where
  H := H
  co := hH
  n := Module.finrank ℂ τ
  ρ := (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ τ)).toMonoidHom.comp τ.ρ
  lc := hs.lc_of_finite.comp (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ τ))

def matrixTestEquiv : τ.Equiv' (matrixTest hH hs).rep :=
  .mk (Module.finBasis ℂ τ).equivFun fun g => LinearMap.ext fun x =>
    (LinearMap.toMatrix_mulVec_repr (Module.finBasis ℂ τ) (Module.finBasis ℂ τ) (τ.ρ g) x).symm

end MatrixTest

theorem test (h : Generic π) (p : Super π) :
    ∃ (t : Test ℂ (GLq q)), t.H = K q ∧ t.rep.IsIrred ∧ 0 < t.mult π ∧
      ∀ (σ : Rep.{0} ℂ (GLq q)), Generic σ → 0 < t.mult σ →
        Super σ ∧ ∃ χ : X q, iner q χ = 1 ∧ σ.IsEquiv (twist π χ) := by
  obtain ⟨m,hm⟩ := first_exists h.ai
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm.occurs
  have := isCompact_iff_compactSpace.mp (co_K q).isCompact
  obtain ⟨τ,f,hτ,fin,hf,hY⟩ := compact_piece (h.smooth.res' (K q)) hne (Y π m)
    (fun k => stable k.prop hv)
  have prof : Profile τ m := by
    refine ⟨fun x => (upper_iff f hf x m).mpr (upper (hY x)), fun x hx =>
      (map_eq_zero_iff f hf).mp (gap h.ai p hm le_rfl (hY x) ((upper_iff f hf x _).mp hx))⟩
  let t := matrixTest (co_K q) hτ.smooth
  let e : τ.Equiv' t.rep := matrixTestEquiv (co_K q) hτ.smooth
  have hir : t.rep.IsIrred := hτ.irred.of_isEquiv e.isEquiv
  refine ⟨t,rfl,hir,(t.mult_pos_iff h.adm).mpr ?_,?_⟩
  · have := hir.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (0:t.rep)
    exact ⟨f.comp' e.symm'.hom',x,(map_ne_zero_iff f hf).mpr
      ((map_ne_zero_iff _ e.symm'.injective).mpr hx)⟩
  intro σ k hk
  have := (t.mult_pos k.adm).mp hk
  obtain ⟨g,hg⟩ := exists_ne (0:t.Hom σ)
  have := hτ.nontrivial
  obtain ⟨χ,hχ,he⟩ := unique f h hf k (Rep.Hom'.comp' g e.hom')
    ((hir.injective hg).comp e.injective) prof
  exact ⟨(p.twist χ).congr he.symm,χ,hχ,he⟩

end SuperTest

theorem Types.assemblyStep : Types where
  param_test := GLq.param_test
  super_test := SuperTest.test
  dia_iff := GLq.dia_iff
  dia_le_two := GLq.dia_le_two
  force_super := GLq.force_super

theorem Readout.assemblyStep : Readout where
  ksup := SuperTest.ksup
  upInv_spec := GLq.upInv_spec

end OAI.NumberTheory.Transcendence.Modularity.GLq
