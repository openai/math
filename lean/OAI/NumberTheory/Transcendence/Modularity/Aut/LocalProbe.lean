module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalJacquet
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalOperators
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp

/-!
# Principal-series type probes

Character projector, positive level and type, invertibility of U
(with a universal formula via finite averaging), Jacquet detection.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

open MonoidAlgebra

namespace Project

variable {G : Type} [Group G] [TopologicalSpace G]
    {H : Subgroup G} (π : Rep.{0} ℂ G) (χ : SmChar H)

abbrev space := π.FixedChar χ.toMonoidHom

abbrev cut := (π.res' H).twist χ⁻¹.toMonoidHom

theorem cut_act (g v) : (cut π χ).ρ g v = (χ g)⁻¹ • π.ρ g v := rfl

def proj : Module.End ℂ π := (cut π χ).avg ⊤

theorem proj_mem (v) : proj π χ v ∈ space π χ := by
  intro g
  rw [SmChar.coe_toMonoidHom, ← inv_smul_eq_iff₀ (χ.ne_zero _), ← cut_act]
  exact (cut π χ).ρ_avg (Subgroup.mem_top g) v

theorem proj_act (g : H) (v) : proj π χ (π.ρ g v) = χ g • proj π χ v := by
  rw [← inv_smul_eq_iff₀ (χ.ne_zero _), ← map_smul, ← cut_act]
  exact (cut π χ).avg_ρ (Subgroup.mem_top g) v

variable {π}

theorem smooth_cut (h : π.IsSmooth) : (cut π χ).IsSmooth :=
  (h.res' H).twist χ⁻¹.lc

private theorem co_top (hc : H.IsCO) : IsCompact ((⊤ : Subgroup H) : Set H) :=
  have := isCompact_iff_compactSpace.mp hc.isCompact
  isCompact_univ

def ker : Subgroup G := χ.toMonoidHom.ker.map H.subtype

theorem ker_open (hc : H.IsCO) : IsOpen (ker χ : Set G) :=
  hc.isOpen.isOpenMap_subtype_val _ (χ.lc.isOpen_fiber 1)

theorem fixed (π : Rep.{0} ℂ G) : space π χ ≤ π.Fixed (ker χ) := by
  intro v hv
  apply π.mem_Fixed.mpr
  rintro _ ⟨g,hg,rfl⟩
  exact (hv g).trans (by rw [show χ.toMonoidHom g = 1 from hg, one_smul])

theorem finite (hc : H.IsCO) (h : π.IsAdm) : Module.Finite ℂ (space π χ) :=
  have := h.finite _ (ker_open χ hc)
  Module.Finite.of_injective (Submodule.inclusion (fixed χ π)) (Submodule.inclusion_injective _)

abbrev test (hc : H.IsCO) := Test.ofChar hc χ.toMonoidHom χ.lc

theorem image_mem (hc : H.IsCO) (f : (test χ hc).Hom π) (v) :
    f v ∈ space π χ := fun g => by
  change (π.res' H).ρ g (f v) = _
  rw [← f.map_ρ, Test.ofChar_rep, map_smul]

theorem mult (hc : H.IsCO) (h : π.IsAdm) :
    0 < (test χ hc).mult π ↔ space π χ ≠ ⊥ := by
  have := finite χ hc h
  rw [Test.mult_ofChar,Module.finrank_pos_iff,Submodule.nontrivial_iff_ne_bot]

variable [IsTopologicalGroup G]

theorem apply_proj (hc : H.IsCO) (h : π.IsSmooth)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (f : π →ₗ[ℂ] V) {v w}
    (hf : ∀ g : H, f (π.ρ g v) = χ g • w) : f (proj π χ v) = w :=
  apply_avg_of_const (smooth_cut χ h) (co_top hc) f fun g _ => by
    rw [cut_act,map_smul,inv_smul_eq_iff₀ (χ.ne_zero _),hf]

theorem proj_eq (hc : H.IsCO) (h : π.IsSmooth) {v} (hv : v ∈ space π χ) :
    proj π χ v = v :=
  apply_proj χ hc h LinearMap.id hv

theorem realize (hc : H.IsCO) (t : G) :
    ∃ Z : ℂ[G], ∀ (π : Rep.{0} ℂ G), π.IsSmooth → ∀ v ∈ space π χ,
      π.ρ.asAlgebraHom Z v = proj π χ (π.ρ t v) := by
  let f := (MulAut.conj (t⁻¹)).toMonoidHom.comp H.subtype
  let L : Subgroup H := χ.toMonoidHom.ker ⊓ (ker χ).comap f
  have ho : IsOpen (L : Set H) := (χ.lc.isOpen_fiber 1).inter
    ((ker_open χ hc).preimage (show Continuous f from
      (continuous_const.mul continuous_subtype_val).mul continuous_const))
  let T : Subgroup H := ⊤
  have := isCompact_iff_compactSpace.mp (show IsCompact (T : Set H) from co_top hc)
  have := (L.subgroupOf T).quotient_finite_of_isOpen (ho.preimage continuous_subtype_val)
  let := Fintype.ofFinite (T ⧸ L.subgroupOf T)
  refine ⟨(L.relIndex T : ℂ)⁻¹ • (∑ g : T ⧸ L.subgroupOf T,
    (χ g.out)⁻¹ • of ℂ G (g.out.val.val * t)), fun π h v hv => ?_⟩
  have mem : π.ρ t v ∈ (cut π χ).Fixed L := by
    apply (Rep.mem_Fixed _).mpr
    intro g hg
    rw [cut_act, show χ g = 1 from hg.1, inv_one, one_smul, ← act_mul,
      show g.val * t = t * f g by change _ = _ * (t⁻¹ * g.val * _); simp [mul_assoc]]
    rw [act_mul, π.mem_Fixed.mp (fixed χ π hv) (f g) hg.2]
  have e := (smooth_cut χ h).avg_eq_cosets (K := T) (co_top hc) mem
  change proj π χ _ = _ at e
  rw [e,map_smul,map_sum,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [cut_act,map_smul,LinearMap.smul_apply]
  simp

end Project

variable {q : Primes}

/-- Minimal *positive* depth through which the character ratio factors. -/
structure ProbeDepth (x y : XI q) (m : ℕ) : Prop where
  pos : 0 < m
  eq (u : ℚ_[q]ˣ) (hu : ‖u.val‖ = 1) (hs : ‖u.val-1‖ ≤ r q ^ m) :
    byUnit q x u = byUnit q y u
  sharp (hm : 1 < m) :
    ∃ u : ℚ_[q]ˣ, ‖u.val‖ = 1 ∧ ‖u.val-1‖ ≤ r q ^ (m-1) ∧ byUnit q x u ≠ byUnit q y u

theorem exists_probeDepth (x y : XI q) : ∃ m, ProbeDepth x y m := by
  classical
  let P (m : ℕ) := ∀ u : ℚ_[q]ˣ, ‖u.val‖ = 1 → ‖u.val-1‖ ≤ r q ^ m →
    byUnit q x u = byUnit q y u
  let χ := detCh (byUnit q x / byUnit q y)
  have h : ∃ m, 0 < m ∧ P m := by
    obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop 0).and
      (eventually_Kp_le χ.toMonoidHom.ker (χ.lc.isOpen_fiber 1))).exists
    refine ⟨m,hm,fun u hu hs => ?_⟩
    have e : χ (a q u) = 1 := h ((a_mem_Kp ..).mpr ⟨hu,hs⟩)
    rwa [detCh_apply,G2.det_a,SmChar.div_apply,div_eq_one_iff_eq (SmChar.ne_zero _ _)] at e
  refine ⟨_,(Nat.find_spec h).1,(Nat.find_spec h).2,fun hm => ?_⟩
  by_contra! hn
  exact Nat.find_min h (by omega : Nat.find h - 1 < _) ⟨by omega,hn⟩

namespace ProbeDepth

variable {m : ℕ} {x y : XI q}

theorem sharp_of_ne (hp : ProbeDepth x y m) (hne : x ≠ y) :
    ∃ u : ℚ_[q]ˣ, ‖u.val‖ = 1 ∧ ‖u.val-1‖ ≤ r q ^ (m-1) ∧ byUnit q x u ≠ byUnit q y u := by
  rcases eq_or_lt_of_le (show 1 ≤ m from hp.pos) with rfl | hm
  · obtain ⟨u,hu⟩ := not_forall.mp (mt SmChar.ext hne)
    refine ⟨uq q u,norm_uq ..,?_,by simpa [byUnit_apply]⟩
    simpa using (disk q 0).sub_mem ((mem_disk_zero ..).mpr (norm_uq q u).le)
      (by simp)
  · exact hp.sharp hm

theorem of_eq (x : XI q) : ProbeDepth x x 1 :=
  ⟨by decide,fun _ _ _ => rfl,by simp⟩

theorem of_tame (x y : XT q) : ProbeDepth (tame q x) (tame q y) 1 := by
  refine ⟨by decide,fun u hu hs => ?_,by simp⟩
  obtain ⟨v,rfl⟩ := (uq_range ..).mpr hu
  have e : rf q v = 1 := (rf_eq q v 1).mpr (by simpa using hs) |>.trans (map_one _)
  simp [byUnit_apply,tame_apply,e]

def lowerRight (hm : 0 < m) (g : K0 q m) : ℚ_[q]ˣ :=
  Units.mk0 (g.val 1 1)
    (norm_ne_zero_iff.mp (by rw [norm_I_11 _ _ (K0_anti q hm g.property)]; simp))

theorem lowerRight_norm (hm : 0 < m) (g : K0 q m) : ‖(lowerRight hm g).val‖ = 1 :=
  norm_I_11 _ _ (K0_anti q hm g.property)

theorem continuous_lowerRight (hm : 0 < m) :
    Continuous (lowerRight (q := q) hm) :=
  Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr <| by
    change Continuous (fun g : K0 q m => g.val 1 1)
    fun_prop

theorem ratio_mul (hp : ProbeDepth x y m) (g h : K0 q m) :
    (byUnit q y / byUnit q x) (lowerRight hp.pos (g*h)) =
    (byUnit q y / byUnit q x) (lowerRight hp.pos g) *
    (byUnit q y / byUnit q x) (lowerRight hp.pos h) := by
  rw [← map_mul, ← div_eq_one_iff_eq (SmChar.ne_zero _ _), ← map_div,
    SmChar.div_apply,div_eq_one_iff_eq (SmChar.ne_zero _ _)]
  symm
  apply hp.eq
  · simp [lowerRight_norm]
  · rw [Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div]
    simp only [Units.val_mul,norm_mul,lowerRight_norm,mul_one,div_one]
    have hs := ((mem_K0 ..).mp g.property).2
    have ht := ((mem_K ..).mp (K0_le _ _ h.property)).1 0 1
    simpa [lowerRight,Matrix.mul_apply,Fin.sum_univ_two] using
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (by simpa using hs)

/-- Probe character. -/
def char (hp : ProbeDepth x y m) : SmChar (K0 q m) where
  toFun g := detCh (byUnit q x) g * (byUnit q y / byUnit q x) (lowerRight hp.pos g)
  map_one' := by
    rw [show lowerRight (q := q) hp.pos 1 = 1 by ext; rfl]
    simp
  map_mul' g h := by rw [hp.ratio_mul, Subgroup.coe_mul, map_mul,mul_mul_mul_comm]
  lc' := ((detCh (byUnit q x)).lc.comp_continuous continuous_subtype_val).mul
    ((byUnit q y / byUnit q x).lc.comp_continuous (continuous_lowerRight hp.pos))

theorem char_eq (hp : ProbeDepth x y m) (g : K0 q m) :
    hp.char g = byUnit q x g.val.det *
      (byUnit q y / byUnit q x) (lowerRight hp.pos g) := rfl

theorem char_gauss (hp : ProbeDepth x y m) (g : K0 q m) {s t u v}
    (he : g.val = n q s * a q u * d q v * l q t) :
    hp.char g = byUnit q x u * byUnit q y v := by
  have hbr : lowerRight hp.pos g = v := by
    ext
    change g.val 1 1 = _
    rw [he]; simp
  rw [char_eq,hbr,SmChar.div_apply,he]
  simp only [map_mul,G2.det_n,G2.det_l,G2.det_a,G2.det_d,one_mul,mul_one]
  field_simp

variable (hp : ProbeDepth x y m)

theorem char_K1 {g} (hg : g ∈ K1 q m) :
    hp.char ⟨g,K1_le_K0 _ _ hg⟩ = byUnit q x g.det := by
  rw [char_eq, SmChar.div_apply,hp.eq _ (lowerRight_norm hp.pos ⟨g,K1_le_K0 _ _ hg⟩) (((mem_K1 ..).mp hg).2.2)]
  simp

theorem char_same (hp : ProbeDepth x x m) (g : K0 q m) :
    hp.char g = byUnit q x g.val.det := by simp [char_eq]

theorem char_n (t) (h) : hp.char ⟨n q t,h⟩ = 1 := by
  rw [char_eq,show lowerRight hp.pos ⟨n q t,h⟩ = 1 by ext; simp [lowerRight]]
  simp

theorem char_l (t) (h) : hp.char ⟨l q t,h⟩ = 1 := by
  rw [char_eq,show lowerRight hp.pos ⟨l q t,h⟩ = 1 by ext; simp [lowerRight]]
  simp

theorem char_a (u) (h) : hp.char ⟨a q u,h⟩ = byUnit q x u := by
  rw [char_eq,show lowerRight hp.pos ⟨a q u,h⟩ = 1 by ext; simp [lowerRight]]
  simp

theorem char_d (u) (h) : hp.char ⟨d q u,h⟩ = byUnit q y u := by
  rw [char_eq,show lowerRight hp.pos ⟨d q u,h⟩ = u by ext; simp [lowerRight]]
  simp
  field_simp

theorem char_tame (x y : XT q) :
    (of_tame x y).char.toMonoidHom = dia q x y := by
  ext g
  obtain ⟨s,t,u,v,hs,ht,hu,hv,e⟩ := gauss_K0 q _ Nat.zero_lt_one g.property
  obtain ⟨u,rfl⟩ := (uq_range ..).mpr hu
  obtain ⟨v,rfl⟩ := (uq_range ..).mpr hv
  have fst : (iRed q g).1 = rf q u := by
    rw [iRed_fst_eq,e]
    simp
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (by simpa using ht)
  have snd : (iRed q g).2 = rf q v := by
    rw [iRed_snd_eq,e]; simp [(r_pos q).le]
  rw [SmChar.coe_toMonoidHom,(of_tame x y).char_gauss g e,dia_apply,fst,snd]
  simp [byUnit_apply,tame_apply]

open Project

abbrev probe (π : Rep.{0} ℂ (GLq q)) := space π hp.char

variable {π : Rep.{0} ℂ (GLq q)} {v : π}

theorem act (hv : v ∈ hp.probe π) (g) (hg : g ∈ K0 q m) :
    π.ρ g v = hp.char ⟨g,hg⟩ • v :=
  hv ⟨g,hg⟩

theorem nfix (hv : v ∈ hp.probe π) : NFix π 0 v := by
  intro t ht
  rw [hp.act hv _ ((n_mem_K0 ..).mpr (by simpa using ht)), char_n, one_smul]

theorem act_a (hv : v ∈ hp.probe π) {u : ℚ_[q]ˣ} (hu : ‖u.val‖ = 1) :
    π.ρ (a q u) v = byUnit q x u • v := by
  rw [hp.act hv _ ((a_mem_K0 ..).mpr hu), char_a]

theorem act_d (hv : v ∈ hp.probe π) {u : ℚ_[q]ˣ} (hu : ‖u.val‖ = 1) :
    π.ρ (d q u) v = byUnit q y u • v := by
  rw [hp.act hv _ ((d_mem_K0 ..).mpr hu), char_d]

theorem mem (hn : NFix π 0 v) (hl : LFix π m v)
    (ha : ∀ u : ℚ_[q]ˣ, ‖u.val‖ = 1 → π.ρ (a q u) v = byUnit q x u • v)
    (hd : ∀ u : ℚ_[q]ˣ, ‖u.val‖ = 1 → π.ρ (d q u) v = byUnit q y u • v) :
    v ∈ hp.probe π := by
  intro g
  obtain ⟨s,t,u,w,hs,ht,hu,hw,e⟩ := gauss_K0 q _ hp.pos g.property
  rw [SmChar.coe_toMonoidHom,hp.char_gauss g e,e, act_mul,act_mul,act_mul,
    hl t (by simpa [mem_disk]),hd _ hw,map_smul,ha _ hu,map_smul,map_smul,
    hn s (by simpa),mul_smul,smul_comm]

theorem U_mem (hv : v ∈ hp.probe π) : U π v ∈ hp.probe π := by
  have step g (hg : g ∈ K1 q m) :
      π.ρ g (U π v) = hp.char ⟨g,K1_le_K0 _ _ hg⟩ • U π v := by
    apply U_covariance hp.pos hg
    intro h hh _ e
    rw [hp.act hv _ (K1_le_K0 _ _ hh), hp.char_K1 hh, hp.char_K1 hg,e]
  intro g
  obtain ⟨t,h,hh,e⟩ := K0_eq_z_mul hp.pos g.property
  let h' : K0 q m := ⟨h,K1_le_K0 _ _ hh⟩
  let t' : K0 q m := ⟨z q (uq q t),by rw [← G2.a_d]; exact mul_mem (by simp) (by simp)⟩
  rw [SmChar.coe_toMonoidHom,e,act_mul,step h hh,map_smul,z_U,hp.act hv _ t'.property,
    map_smul,show g = t' * h' from Subtype.ext e,map_mul,mul_smul,smul_comm]

theorem finite_probe (h : π.IsAdm) : Module.Finite ℂ (hp.probe π) :=
  Project.finite hp.char (co_K0 ..) h

theorem probe_one (π : Rep.{0} ℂ (GLq q)) :
    (of_eq 1).probe π = π.Fixed (I q) := by
  have : (of_eq (1 : XI q)).char.toMonoidHom = 1 := by
    ext
    simp [char_same]
  rw [probe,space,this,Rep.fixedChar_one]

end ProbeDepth

theorem exchange (s r : ℚ_[q]) (u : ℚ_[q]ˣ) (he : s * r = u.val - 1) :
    n q s * l q r * d q u = l q (r / u.val) * a q u * n q s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · rw [he]; ring
  · exact mul_comm ..
  · rw [mul_comm,he,sub_add_cancel]

namespace ProbeDepth

open Project

variable {m : ℕ} {x y : XI q} (hp : ProbeDepth x y m)
  {π : Rep.{0} ℂ (GLq q)} {v : π}

theorem vanish (hne : x ≠ y) (hv : v ∈ hp.probe π) {s : ℚ_[q]} (hs : ‖s‖ = (r q)⁻¹) :
    proj π hp.char (π.ρ (n q s) v) = 0 := by
  obtain ⟨u,hu,hclose,hne'⟩ := hp.sharp_of_ne hne
  let t := (u.val-1)/s
  have ht : ‖t‖ ≤ r q ^ m := by
    rw [norm_div,hs,div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right hclose (r_pos q).le).trans_eq (by
      rw [← pow_succ,Nat.sub_add_cancel hp.pos])
  have e := congrArg (fun g => proj π hp.char (π.ρ g v)) (exchange s t u
    (mul_div_cancel₀ _ (norm_pos_iff.mp (hs.symm ▸ inv_pos.mpr (r_pos q)))))
  have pr g (hg : g ∈ K0 q m) w :
      proj π hp.char (π.ρ g w) = hp.char ⟨g,hg⟩ • proj π hp.char w :=
    proj_act π hp.char ⟨g,hg⟩ w
  simp only [act_mul] at e
  rw [hp.act_d hv hu,map_smul,hp.act hv _ ((l_mem_K0 ..).mpr ht),char_l,
    one_smul,map_smul,map_smul,
    pr _ ((l_mem_K0 ..).mpr (by rw [norm_div,hu,div_one]; exact ht)),
    char_l,one_smul,pr _ ((a_mem_K0 ..).mpr hu),char_a] at e
  by_contra h
  exact hne' (smul_left_injective ℂ h e.symm)

theorem norm_rep {i : Fin q.val} (hi : i ≠ 0) : ‖(i.val : ℚ_[q])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr (q.prop.coprime_iff_not_dvd.mpr
    (fun hd => i.isLt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))) hd)))

theorem inverse :
    ∃ Z : ℂ[GLq q], ∀ (π : Rep.{0} ℂ (GLq q)), π.IsSmooth →
      ∀ v ∈ hp.probe π, π.ρ.asAlgebraHom Z (U π v) = v := by
  by_cases he : x = y
  · subst y
    have hm : m = 1 := by
      by_contra h
      obtain ⟨_,_,_,hn⟩ := hp.sharp (lt_of_le_of_ne hp.pos (Ne.symm h))
      exact hn rfl
    subst m
    refine ⟨algInvI q,fun π _ v hv => algInvI_U (byUnit q x) fun g hg => ?_⟩
    exact (hp.act hv g hg).trans (by rw [hp.char_same])
  obtain ⟨Z,hZ⟩ := realize hp.char (co_K0 ..) (a q (πq q)⁻¹)
  refine ⟨Z,fun π h v hv => ?_⟩
  rw [hZ π h _ (hp.U_mem hv), U_apply, map_sum,map_sum]
  simp only [← act_mul, ← mul_assoc]
  simp only [G2.a_n, mul_assoc, ← map_mul,inv_mul_cancel,map_one,mul_one]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simpa using proj_eq hp.char (co_K0 ..) h hv
  · intro i _ hi
    apply hp.vanish he hv
    rw [norm_mul,norm_rep hi,mul_one,norm_ordq,ordq_inv,ordq_πq,zpow_neg,zpow_one]

theorem j_eq_zero (h : π.IsSmooth) (hv : v ∈ hp.probe π) (hj : j π v = 0) : v = 0 := by
  refine j_inj_of_U h (hp.probe π) (fun _ => hp.nfix) (fun _ => hp.U_mem) ?_ hv hj
  intro w hw he
  obtain ⟨_,hZ⟩ := hp.inverse
  rw [← hZ π h w hw, he,map_zero]

theorem j_inj (h : π.IsSmooth) : Set.InjOn (j π) (hp.probe π) :=
  fun _ hv _ hw he => sub_eq_zero.mp (hp.j_eq_zero h ((hp.probe π).sub_mem hv hw)
    (by rw [map_sub,he,sub_self]))

theorem super (h : π.IsAI) (p : Super π) (hv : v ∈ hp.probe π) : v = 0 :=
  hp.j_eq_zero h.smooth hv ((p.jac h).allEq _ _)

theorem byUnit_iner (α : X q) {u : ℚ_[q]ˣ} (hu : ‖u.val‖ = 1) :
    byUnit q (iner q α) u = α u := by
  obtain ⟨u,rfl⟩ := (uq_range ..).mpr hu
  simp [byUnit_apply,iner_apply]

variable {α β : X q}

theorem probe_of_occurs (h : π.IsSmooth) (p : Occurs π α β)
    (hx : iner q α = x) (hy : iner q β = y) : hp.probe π ≠ ⊥ := by
  subst x y
  obtain ⟨f,hf⟩ := p
  let ev := psEval α β 1 ∘ₗ f.toLinearMap
  obtain ⟨v,hv⟩ := psEval_nonzero hf
  obtain ⟨k,_,hk⟩ := exists_Kp_level h v
  let u := πq q ^ k
  let w := π.ρ (a q u) v
  have lw : LFix π m w := (lfix_Kp hk).a u (by simp [u])
  have ew : ev w ≠ 0 := by
    change psEval _ _ 1 (f (π.ρ (a q u) v)) ≠ 0
    rw [f.map_ρ,psEval_eval,← mul_one (a q u),psEval_a]
    simp [hv]
  have ep : ev (proj π hp.char w) = ev w := by
    apply apply_proj _ (co_K0 ..) h
    intro g
    obtain ⟨s,t,r,l,_,ht,hr,hl,e⟩ := gauss_K0 q _ hp.pos g.property
    rw [hp.char_gauss g e,e,act_mul,lw t (by simpa [mem_disk])]
    change psEval _ _ 1 (f _) = _
    rw [f.map_ρ,psEval_eval,mul_assoc,psEval_n,psEval_a, ← mul_one (d q l),psEval_d,
      byUnit_iner _ hr, byUnit_iner _ hl,ν_apply,(ordq_zero ..).mpr hr,zpow_zero,one_mul,
      smul_eq_mul,mul_assoc]
    rfl
  exact fun e => ew (by
    have hm : proj π hp.char w ∈ hp.probe π := proj_mem _ _ _
    rw [e,Submodule.mem_bot] at hm
    rw [← ep,hm,map_zero])

theorem A_uq (hv : v ∈ hp.probe π) (u : ℤ_[q]ˣ) :
    A π (uq q u) (j π v) = x u • j π v := by
  rw [A_j,hp.act_a hv (norm_uq ..)]
  simp [byUnit_apply,ν_apply]

theorem occurs_of_probe {f} (hf : JacFlag π α β f) (p : Occurs π α β) (h : π.IsSmooth)
    (hne : hp.probe π ≠ ⊥) :
    ∃ γ δ, Occurs π γ δ ∧ iner q γ = x ∧ iner q δ = y := by
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨γ,δ,-,p',ha,hd⟩ := hf.detect p h fun e => hne (hp.j_eq_zero h hv e)
  refine ⟨γ,δ,p',SmChar.ext fun u => (ha _ _ (hp.A_uq hv u)).symm,SmChar.ext fun u =>
    (hd (uq q u) (y u) ?_).symm⟩
  rw [hp.act_d hv (norm_uq ..)]
  simp [byUnit_apply]

end ProbeDepth

theorem units_induction {P : ℚ_[q]ˣ → Prop}
    (hu : ∀ u, P (uq q u)) (hp : P (πq q)) (hn : P (πq q)⁻¹)
    (hm : ∀ x y, P x → P y → P (x * y)) (x) : P x := by
  rw [← uq_up_mul q x]
  apply hm _ _ (hu _)
  induction ordq q x using Int.induction_on with
  | zero => simpa using hu 1
  | succ _ ih => rw [zpow_add, zpow_one]; exact hm _ _ ih hp
  | pred _ ih => rw [sub_eq_add_neg,zpow_add,zpow_neg _ 1,zpow_one]; exact hm _ _ ih hn

namespace ProbeDepth

variable {m : ℕ} {x y : XI q} (hp : ProbeDepth x y m)

theorem realize_A (t) :
    ∃ Z : ℂ[GLq q], ∀ (π : Rep.{0} ℂ (GLq q)), π.IsAdm →
      ∀ v ∈ hp.probe π, π.ρ.asAlgebraHom Z v ∈ hp.probe π ∧
        j π (π.ρ.asAlgebraHom Z v) = A π t (j π v) := by
  induction t using units_induction with
  | hu u =>
    refine ⟨x u • 1,fun π _ v hv => ?_⟩
    rw [map_smul,map_one,LinearMap.smul_apply,Module.End.one_apply,hp.A_uq hv]
    exact ⟨(hp.probe π).smul_mem _ hv, map_smul ..⟩
  | hp =>
    refine ⟨algU q, fun π _ v hv => ?_⟩
    rw [algU_action]
    exact ⟨hp.U_mem hv, j_U ..⟩
  | hn =>
    obtain ⟨Z,hZ⟩ := hp.inverse
    refine ⟨Z, fun π h v hv => ?_⟩
    have := hp.finite_probe h
    obtain ⟨hm,he⟩ := inverse_mem _ (U π) (π.ρ.asAlgebraHom Z)
      (fun _ => hp.U_mem) (hZ π h.smooth) hv
    refine ⟨hm, ?_⟩
    conv => rhs; rw [← he,j_U, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel,map_one,Module.End.one_apply]
  | hm s t is it =>
    obtain ⟨Z,hZ⟩ := is
    obtain ⟨W,hW⟩ := it
    refine ⟨Z * W, fun π h v hv => ?_⟩
    obtain ⟨hm,he⟩ := hW π h _ hv
    rw [map_mul,Module.End.mul_apply,map_mul,Module.End.mul_apply, ← he]
    exact hZ π h _ hm

theorem realize_scalar (t : ℚ_[q]ˣ) :
    ∃ Z : ℂ[GLq q], ∀ (π : Rep.{0} ℂ (GLq q)), π.IsAdm →
      ∀ α β f, JacFlag π α β f → ∀ v ∈ hp.probe π,
        π.ρ.asAlgebraHom Z v = (α t + β t) • v := by
  obtain ⟨X,hX⟩ := hp.realize_A t
  obtain ⟨Y,hY⟩ := hp.realize_A t⁻¹
  refine ⟨X + (ν q t)⁻¹ • (of ℂ _ (z q t) * Y),
    fun π h α β f hf v hv => ?_⟩
  rw [map_add,map_smul,map_mul,Representation.asAlgebraHom_of,LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.mul_apply,hf.central,
    SmChar.mul_apply,SmChar.mul_apply,mul_assoc,mul_smul, inv_smul_smul₀ ((ν q).ne_zero t)]
  obtain ⟨mx,ex⟩ := hX π h v hv
  obtain ⟨my,ey⟩ := hY π h v hv
  refine hp.j_inj h.smooth ((hp.probe π).add_mem mx ((hp.probe π).smul_mem _ my))
    ((hp.probe π).smul_mem _ hv) ?_
  rw [map_add,map_smul,map_smul,ex,ey,hf.scalar]

end ProbeDepth

end OAI.NumberTheory.Transcendence.Modularity.GLq
