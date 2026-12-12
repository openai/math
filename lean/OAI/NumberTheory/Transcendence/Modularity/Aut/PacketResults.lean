module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Multiplicity
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct
import OAI.NumberTheory.Transcendence.Modularity.Aut.Spectrum
import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Pairing

/-!
# Automorphic packets: further properties

Conclusion of Packets (twists, Euler, center, away representations).
Multiplicity spaces.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open GLq

namespace Spectrum

variable [Bridge] [ProductTheory] [Levels]

section

variable [Spherical] [Classify]

theorem weightTwo_aux (q : Primes) {v : A.rep 2}
    (hv : v ∈ GLAd.fixedAt (A.rep 2) (K q))
    (he : GLAd.opT (A.rep 2) q v = ((q : ℂ) + 1) • v) : v = 0 := by
  classical
  let e : (A.rep 2).Equiv' (Rep.dsum (A.parts 0)) :=
    (Representation.IntertwiningMap.ofBijective _ (decomp 0)).symm
  refine e.injective (Rep.dsum_ext _ fun f => ?_)
  rw [map_zero, map_zero]
  let p : (A.rep 2).Hom' f.gl := (Rep.dsumProj _ f).comp' e.hom'
  change p v = 0
  by_contra hn
  have hw : p v ∈ GLAd.fixedAt f.gl (K q) :=
    (p.pull (GLAd.single q)).mem_Fixed hv
  have L := label f q
  have hg := L.good_of_gl (hasFactor f q) fun h => hn (Submodule.mem_bot _ |>.mp (h ▸ hw))
  have eq : GLAd.opT f.gl q (p v) = f.T q • p v :=
    L.T_gl (hasFactor f q) hw
  rw [← p.map_opT, he, map_smul] at eq
  exact f.prime_ne q.2 (q.2.coprime_iff_not_dvd.mpr hg)
    (smul_left_injective ℂ hn eq.symm)

end

section

variable {m : ℕ} (f : NF m)

theorem central_gl (x) (v) :
    f.gl.ρ (GLAd.z x) v = f.central x • v := by
  obtain ⟨χ,hc,he⟩ := (gl_ai f).character_of_center GLAd.continuous_z
    (fun x => (Subgroup.mem_center_iff ..).mpr fun _ => (GLAd.z_comm ..).symm)
  have h : ∃ η : SmChar Ifd, ∀ y w, f.gl.ρ (GLAd.z y) w = η y • w :=
    ⟨⟨χ,hc⟩,he⟩
  exact Classical.epsilon_spec h x v

theorem central_vec (x) :
    (A.rep (m+2)).ρ (GLAd.z x) f.vec = f.central x • f.vec := by
  rw [← f.incl_glVec, ← f.incl.map_ρ, central_gl, map_smul]

theorem central_rat (x : ℚˣ) :
    f.central (Ifd.rat x) = (x.val : ℂ) ^ m := by
  have h := smul_left_injective ℂ (vec_ne f) ((central_vec f _).symm.trans (Bridge.center _ x))
  simpa using h

theorem central_loc (q : Primes) :
    IsCentral (f.loc q) (Ifd.localChar f.central q) := by
  have := (gl_ai f).nontrivial
  obtain ⟨F,hF⟩ := (hasFactor f q).exists_surjective
  intro x v
  obtain ⟨w,rfl⟩ := hF v
  rw [← F.map_ρ, ← map_smul]
  apply congrArg F
  change f.gl.ρ _ _ = _
  rw [← GLAd.z_single]
  exact central_gl ..

end

section

variable (f : NF 0) (ht : f.eps = 1)

include ht

theorem central_triv : f.central = 1 := by
  ext x
  have hu := Ifd.normalize_mem x
  let y := x * Ifd.rat (Ifd.abs x)
  obtain ⟨γ,-,-,he⟩ := Bridge.vec_K0 f
    ⟨GLAd.z y, (GLAd.z_mem_K0 ..).mpr hu⟩
  have h := smul_left_injective ℂ (vec_ne f) ((central_vec f y).symm.trans he)
  rw [ht] at h
  have hy : f.central y = 1 :=
    h.trans (MulChar.one_apply (MulChar.apply_ne_zero_iff.mp (h ▸ f.central.ne_zero y)))
  rwa [map_mul, central_rat, pow_zero, mul_one] at hy

theorem central_triv_loc (q) : IsCentral (f.loc q) 1 :=
  fun x v => (central_loc f q x v).trans (by rw [Ifd.localChar_apply, central_triv f ht]; rfl)

theorem euler_bad [Spherical] (q : Primes) (hb : ¬ f.Good q) :
    (∀ χ, IsSt (f.loc q) χ → iner q χ = 1 → f.a q = χ (πq q)) ∧
      ((¬ ∃ χ, IsSt (f.loc q) χ ∧ iner q χ = 1) → f.a q = 0) := by
  have g := generic f q
  have c := central_triv_loc f ht q
  have hi : (f.loc q).Fixed (I q) ≠ ⊥ ↔ ∃ χ, IsSt (f.loc q) χ ∧ iner q χ = 1 := by
    rw [Spherical.i_iff g, ← good_iff, or_iff_right hb]
  -- Project the newvector nontrivially; its U eigenvalue is f.a q
  obtain ⟨F,hF⟩ := (hasFactor f q).exists_detect (glVec_ne f)
  let v := F f.glVec
  have he : U (f.loc q) v = f.a q • v := by
    rw [← map_U, ← map_smul]
    refine congrArg F (f.incl_injective ?_)
    rw [map_smul, f.incl.map_opU, f.incl_glVec]
    exact Bridge.vec_U f q hb
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (mt (good_iff_fact f q).mpr hb)
  have hv : v ∈ (f.loc q).Fixed (K1 q m.succ) :=
    hm ▸ F.mem_Fixed (glVec_fixed_q f q)
  constructor
  · intro χ hp hu
    -- I-invariant and nonspherical forces exponent 1
    have h := hi.mpr ⟨χ,hp,hu⟩
    have eq := Levels.kOne_one g c (map_one _)
    rw [← eq, kOne_iff, hm] at h
    obtain rfl : m = 0 := by omega
    rw [eq] at hv
    exact smul_left_injective ℂ hF (he.symm.trans (Spherical.U_st g hp hu hv))
  · intro hn
    by_contra ha
    have h := Levels.i_of_U g c (map_one _) hv ha he
    exact hn (hi.mp (fun e => hF (Submodule.mem_bot _ |>.mp (e ▸ h))))

end

section

open MixedTate.Modular

omit [Bridge] [ProductTheory] [Levels] in
theorem twist_forms (k : ℕ) (χ : GLAd →* ℂ) (hc : IsLocallyConstant χ)
    (hr : ∀ γ, χ (GLQr.ad γ) = 1) :
    ∃ i : ((A.rep k).twist χ).Hom' (A.rep k), Function.Injective i := by
  have hform (v : A.rep k) : A.IsForm k (fun g => χ g • v.val g) :=
    ⟨fun _ => ((A.form v).isGlobal _).smul _, fun γ g => by
      rw [map_mul, hr, one_mul, (A.form v).slash, rat_smul_slash (adj_pos γ.property)],
      hc.comp₂ (A.form v).smooth (· • ·)⟩
  let F : A.rep k →ₗ[ℂ] A.rep k :=
    { toFun := fun v => ⟨_, hform v⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => smul_add ..)
      map_smul' := fun c v => Subtype.ext (funext fun g => smul_comm (χ g) c (v.val g)) }
  refine ⟨Rep.hom _ _ F ?_, ?_⟩
  · intro y v
    refine Subtype.ext (funext fun x => ?_)
    change χ x • χ y • v.val (x*y) = χ (x*y) • _
    rw [map_mul, mul_smul]
  · intro v w h
    exact Subtype.ext (funext fun x => smul_right_injective _
      ((Group.isUnit x).map χ).ne_zero (congrArg (fun u => u.val x) h))

theorem twist_exists_global {m : ℕ} (f : NF m) (χ : GLAd →* ℂ) (hc : IsLocallyConstant χ)
    (hr : ∀ γ, χ (GLQr.ad γ) = 1) :
    ∃ g : NF m, g.gl.IsEquiv (f.gl.twist χ) := by
  obtain ⟨i,hi⟩ := twist_forms (m+2) χ hc hr
  let j := i.comp' (f.incl.twist χ)
  have hj : Function.Injective j := hi.comp f.incl_injective
  have he : (f.gl.twist χ).IsEquiv j.range'.rep := ⟨j.equivRange hj⟩
  obtain ⟨g,hg⟩ := simple_eq _ (((gl_ai f).irred.twist χ).of_isEquiv he)
  rw [← hg] at he
  exact ⟨g,he.symm⟩

open Filter

theorem exists_twist [Spherical] [Classify] {m : ℕ} (f : NF m) (χ : Ifd →* ℂ)
    (hc : IsLocallyConstant χ) (hr : ∀ x : ℚˣ, 0 < x.val → χ (Ifd.rat x) = 1) :
    ∃ g : NF m, g.gl.IsEquiv (f.gl.twist (χ.comp GLAd.det)) ∧
      (∀ q, (g.loc q).IsEquiv (twist (f.loc q) (Ifd.localChar ⟨χ,hc⟩ q))) ∧
      ∀ᶠ q in cofinite,
        g.T q = χ (Ifd.single q (πq q)) * f.T q ∧
        g.S q = χ (Ifd.single q (πq q)) ^ 2 * f.S q := by
  let ν := χ.comp GLAd.det
  let ξ := Ifd.localChar ⟨χ,hc⟩
  have hn : IsLocallyConstant ν := hc.comp_continuous GLAd.continuous_det
  obtain ⟨g,e⟩ := twist_exists_global f ν hn fun γ => by
    rw [MonoidHom.comp_apply, GLQr.det_ad]
    exact hr _ γ.property
  have := (gl_ai g).nontrivial
  have el (q) : (g.loc q).IsEquiv (twist (f.loc q) (ξ q)) := by
    have hf := ((hasFactor f q).twist ν
      (hn.comp_continuous (R.continuous_single ..))).congr_left e.symm
    have eq : ν.comp (GLAd.single q) = (ξ q).toMonoidHom.comp Matrix.GeneralLinearGroup.det :=
      DFunLike.ext _ _ fun x => congrArg χ (GLAd.det_single q x)
    rw [eq] at hf
    exact (hasFactor g q).unique hf
  refine ⟨g,e,el,?_⟩
  filter_upwards [f.good_cofinite, g.good_cofinite] with q hf hg
  obtain ⟨_,_,hp,ht,hs⟩ := (label f q).twist_satake (ξ q) hf
  have hh := (label g q).satake hg (.inl ((el q).trans hp))
  exact ⟨hh.1.trans ht.symm, hh.2.trans hs.symm⟩

end

omit [Bridge] [ProductTheory] [Levels] in
theorem factor_inner
    {G H J : Type} [Group G] [Group H] [Group J] [TopologicalSpace H] [TopologicalSpace J]
    {π : Rep ℂ G} [Nontrivial π] {τ : Rep ℂ H} {σ : Rep ℂ J}
    {i : H →* G} (hp : π.HasFactor i τ)
    (j : J →* H) (hq : π.HasFactor (i.comp j) σ) :
    τ.HasFactor j σ := by
  obtain ⟨F,hF⟩ := hp.exists_injective
  exact hq.of_injective_pull (F.pull j) hF

variable {m : ℕ} (f : NF m)

theorem away_factor (S : Finset Primes) :
    f.gl.HasFactor (R.away K S).subtype (f.away S) :=
  (gl_ai f).hasFactor_away co_K S

theorem away_loc (S : Finset Primes) (q : Primes) (hq : q ∉ S) :
    (f.away S).HasFactor ((R.prAway K S).comp (GLAd.single q)) (f.loc q) := by
  have := (gl_ai f).nontrivial
  refine factor_inner (away_factor f S) _ ?_
  suffices (R.away K S).subtype.comp ((R.prAway K S).comp (GLAd.single q)) =
      GLAd.single q by rw [this]; exact hasFactor f q
  refine DFunLike.ext _ _ fun x => ?_
  let y : R.away K S := ⟨GLAd.single q x,
    (R.mem_away ..).mpr fun r hr => R.single_ne _ (by rintro rfl; exact hq hr) x⟩
  exact congrArg Subtype.val (R.prAway_val _ _ y)

theorem away_inj [Classify] [Spherical] (g : NF m) (S : Finset Primes)
    (e : (f.away S).IsEquiv (g.away S)) : f = g := by
  have := (away_factor f S).ai.nontrivial
  apply strong
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem, f.good_cofinite, g.good_cofinite]
    with q hq hf hg
  exact (label f q).unique (label g q) hf hg ((away_loc f S q hq).unique
    ((away_loc g S q hq).congr_left e.symm))

theorem away_noncommute (S : Finset Primes) :
    ∃ x y, ¬Commute ((f.away S).ρ x) ((f.away S).ρ y) := by
  by_contra! h
  obtain ⟨q,hq⟩ := S.exists_notMem
  obtain ⟨x,v,hv⟩ := (generic f q).nt
  let σ := (f.away S).pull ((R.prAway K S).comp (GLAd.single q))
  have := (away_factor f S).ai.nontrivial
  obtain ⟨F,hF⟩ := (away_loc f S q hq).exists_injective
  let d : ℚ_[q]ˣ := Units.mk0 2 (by norm_num)
  have hc : Commute (σ.ρ (a q d)) (σ.ρ (n q x)) := h _ _
  have ham : a q d * n q x = n q x * n q x * a q d := by
    rw [← AddChar.map_add_eq_mul, ← two_mul]
    exact G2.a_n ..
  have hn : σ.ρ (n q x) = 1 := by
    have e := congrArg σ.ρ ham
    rw [map_mul, map_mul, map_mul, hc.eq] at e
    have hunit g := (Group.isUnit g).map σ.ρ
    exact (hunit _).mul_left_cancel
      (((hunit _).mul_right_cancel e.symm).trans (mul_one _).symm)
  exact hv (hF ((F.map_ρ _ v).trans (LinearMap.congr_fun hn _)))

end Spectrum

open Spectrum in
public theorem Packets.assemblyStep [Bridge] [ProductTheory] [Levels] [Spherical] [Classify] :
    Packets where
  gl_ai f := Spectrum.gl_ai f
  hasFactor f := Spectrum.hasFactor f
  generic f := Spectrum.generic f
  kOne_iff f := Spectrum.kOne_iff f
  good_iff f := Spectrum.good_iff f
  entry_hasFactor := Spectrum.entry_hasFactor
  entry_kOne_iff := Spectrum.entry_kOne_iff
  decomp := Spectrum.decomp
  gl_inj f := Spectrum.gl_inj f
  twisted_decomp := Spectrum.twisted_decomp
  weightTwo_aux := Spectrum.weightTwo_aux
  bound := Spectrum.bound
  central_gl := Spectrum.central_gl
  central_rat := Spectrum.central_rat
  central_loc := Spectrum.central_loc
  central_triv := Spectrum.central_triv
  central_triv_loc := Spectrum.central_triv_loc
  euler_bad f h := Spectrum.euler_bad f h
  exists_twist := Spectrum.exists_twist
  away_factor := Spectrum.away_factor
  away_loc := Spectrum.away_loc
  away_inj f := Spectrum.away_inj f
  away_noncommute := Spectrum.away_noncommute
  entry_gl_ai e := (Spectrum.gl_ai e.f).twist (GLAd.detNegPow_lc _)
  entry_generic e q := (entry_label e q).generic
  entry_good_iff e q := (entry_label e q).good
  twisted_adm k i := (Bridge.adm k).twist (GLAd.detNegPow_lc i)
  away_ai f S := (Spectrum.away_factor f S).ai
  T_loc f := (label f _).T_loc
  S_loc f := (label f _).S_loc
  T_gl f := (label f _).T_gl (Spectrum.hasFactor f _)
  S_gl f := (label f _).S_gl (Spectrum.hasFactor f _)
  good_of_gl f := (label f _).good_of_gl (Spectrum.hasFactor f _)
  satake f := (label f _).satake
  entry_T_loc f := (entry_label f _).T_loc
  entry_S_loc f := (entry_label f _).S_loc
  entry_T_gl f := (entry_label f _).T_gl (Spectrum.entry_hasFactor f _)
  entry_S_gl f := (entry_label f _).S_gl (Spectrum.entry_hasFactor f _)
  entry_good_of_gl f := (entry_label f _).good_of_gl (Spectrum.entry_hasFactor f _)
  entry_satake f := (entry_label f _).satake

namespace MultProof

open GLAd

variable [Packets] {m : ℕ}

def proj (f : NF m) : (A.rep (m+2)).Hom' f.gl := by
  classical
  exact (Rep.dsumProj (A.parts m) f).comp' (A.decomp m).symm.toIntertwiningMap

theorem proj_ext {x y : A.rep (m+2)} (h : ∀ f : NF m, proj f x = proj f y) : x = y := by
  classical
  exact (A.decomp m).symm.injective (Rep.dsum_ext _ h)

theorem proj_incl (f : NF m) (x) : proj f (f.incl x) = x := by
  classical
  rw [← A.decomp_In]
  change Rep.dsumProj _ _ ((A.decomp m).symm _) = x
  rw [(A.decomp m).symm_apply_apply, Rep.dsumProj_In]

section

variable {S : Finset Primes} {u : Away S →* GLAd}
  (hu : u = (Away S).subtype)

include hu

theorem occurs_aux {σ : Rep ℂ (Away S)} (hs : σ.IsIrred)
    (x : σ.Hom' ((A.rep (m+2)).pull u)) (hx : x ≠ 0) :
    ∃ f : NF m, σ.IsEquiv (f.away S) := by
  subst u
  by_contra! hn
  apply hx
  refine DFunLike.ext _ _ fun v => ?_
  change x v = 0
  refine proj_ext fun f => ?_
  have h : ((proj f).pull _).comp' x = 0 :=
    by_contra fun e => hn f ((f.away_factor S).isEquiv_of_incl hs e).symm
  rw [map_zero]
  exact DFunLike.congr_fun h v

theorem proj_mem (f : NF m)
    (x : (f.away S).Hom' ((A.rep (m+2)).pull u)) (v) :
    f.incl (proj f (x v)) = x v := by
  subst u
  refine proj_ext fun g => ?_
  rcases eq_or_ne g f with rfl|hne
  · exact proj_incl ..
  have h : ((proj g).pull _).comp' x = 0 := by
    by_contra hz
    exact hne (g.away_inj f S
      ((g.away_factor S).isEquiv_of_incl (f.away_ai S).irred hz))
  have h' := f.gl_ai.irred.eq_zero g.gl_ai.irred (mt (f.gl_inj g) hne.symm)
    ((proj g).comp' f.incl)
  exact (show proj g _ = 0 from DFunLike.congr_fun h' _).trans
    (DFunLike.congr_fun h v).symm

end

theorem right_factor [ProductTheory] (f : NF m) {S : Finset Primes}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    (e : Away S × H ≃ₜ* GLAd)
    (he : e.toMonoidHom.comp (MonoidHom.inl _ _) = (Away S).subtype) :
    f.gl.HasFactor (e.toMonoidHom.comp (MonoidHom.inr _ _))
      (((A.rep (m+2)).pull e.toMonoidHom).mult (f.away S)) := by
  let π := f.gl.pull e.toMonoidHom
  let σ := f.away S
  let τ := (A.rep (m+2)).pull e.toMonoidHom
  have hp : π.IsAI := f.gl_ai.pullEquiv e
  have hs : π.HasFactor (MonoidHom.inl _ _) σ := (Rep.hasFactor_comp_iff ..).mp
    (he.symm ▸ f.away_factor S)
  rw [Rep.hasFactor_comp_iff]
  refine (hp.hasFactor_mult hs).congr_right (show (π.mult σ).IsEquiv (τ.mult σ) from ?_)
  let i : (π.mult σ).Hom' (τ.mult σ) :=
    Rep.multMap (f.incl.pull _) (Rep.Hom'.id' _)
  let p : (τ.mult σ).Hom' (π.mult σ) :=
    Rep.multMap ((proj f).pull _) (Rep.Hom'.id' _)
  have li : Function.LeftInverse p i := fun x =>
    DFunLike.ext _ _ fun v => proj_incl f (x v)
  have ri : Function.RightInverse p i := fun x =>
    DFunLike.ext _ _ fun v => proj_mem he f x v
  exact ⟨i.ofBijective ⟨li.injective, ri.surjective⟩⟩

omit [Packets] in
theorem left (S : Finset Primes) :
    (splitAway S).symm.toMonoidHom.comp (MonoidHom.inl _ _) = (Away S).subtype := by
  refine DFunLike.ext _ _ fun x => ?_
  change (splitAway S).symm (x,1) = x.val
  simp [splitAway, R.splitFinite_symm]

omit [Packets] in
theorem right (S : Finset Primes) (q : S) :
    ((splitAway S).symm.toMonoidHom.comp (MonoidHom.inr _ _)).comp
      (MonoidHom.mulSingle _ q) = single q := by
  refine DFunLike.ext _ _ fun x => RestrictedProduct.ext _ _ fun p => ?_
  change (R.splitFinite _ S).symm (1, Pi.mulSingle q x) p = R.single GLq.K q.val x p
  by_cases hp : p ∈ S
  · rw [R.splitFinite_symm_mem _ _ _ hp]
    rcases eq_or_ne p q.val with rfl|hne
    · simp
    · exact (Pi.mulSingle_eq_of_ne (fun h => hne (congrArg Subtype.val h)) _).trans
        (R.single_ne _ hne x).symm
  · rw [R.splitFinite_symm_notMem _ _ _ hp, R.single_ne _ (by rintro rfl; exact hp q.property)]
    rfl

end MultProof

open MultProof GLAd in
public theorem Multiplicity.assemblyStep [Packets] [ProductTheory] : Multiplicity where
  occurs {m} S {σ} hai hne :=
    let ⟨_,hx⟩ := exists_ne (0 : (A.onSplit (m+2) S).mult σ)
    occurs_aux (MultProof.left S) hai.irred _ hx
  ai f S := (right_factor f (splitAway S).symm (MultProof.left S)).ai
  hasFactor f S q := by
    have := f.gl_ai.nontrivial
    refine Spectrum.factor_inner (right_factor f _ (MultProof.left S)) _ ?_
    rw [MultProof.right]
    exact f.hasFactor q
  here f q := by
    have := f.gl_ai.nontrivial
    refine (right_factor f (splitHere q).symm ?_).unique ?_
    · refine DFunLike.ext _ _ fun x => ?_
      change (splitHere q).symm (x,1) = x.val
      simp [splitHere_symm]
    · have eq : (splitHere q).symm.toMonoidHom.comp (MonoidHom.inr _ _) = single q := by
        refine DFunLike.ext _ _ fun x => ?_
        change (splitHere q).symm (1,x) = _
        simp [splitHere_symm]
      rw [eq]
      exact f.hasFactor q
  space f S x v := by
    rw [← proj_mem rfl f x v]
    exact ((proj f) (x v)).property

end OAI.NumberTheory.Transcendence.Modularity
