module

import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic

public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseFade
public import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightLattice
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Detection

/-!
# Scripts and operator transfer

A script is an element of the group algebra (usually for tame translates).
Derive operator smallness on clean symbols from vanishing in weight two.
Supply the pre-LLC lattice service and mod-p packet detection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

open Arith Arith.Local GLAd
open scoped CScalar


open MonoidAlgebra

abbrev Script (R : Type) [CommRing R] := R[GLAd]

variable {R S : Type} [CommRing R] [CommRing S] {p : Primes} {m i : ℕ}

/-- Base change. -/
abbrev revise (f : R →+* S) : Script R →+* Script S := mapRingHom _ f

theorem revise_coeff (f : R →+* S) (z : Script R) (g : GLAd) :
    (revise f z).coeff g = f (z.coeff g) := rfl

theorem revise_single (f : R →+* S) (g : GLAd) (r : R) :
    revise f (MonoidAlgebra.single g r) = MonoidAlgebra.single g (f r) :=
  map_single f.toAddMonoidHom _ _

theorem revise_of (f : R →+* S) (g : GLAd) :
    revise f (of R _ g) = of S _ g := by
  rw [of_apply, revise_single, map_one, of_apply]

theorem revise_smul (f : R →+* S) (c : R) (z : Script R) :
    revise f (c • z) = f c • revise f z := by
  ext g
  exact map_mul f _ _

theorem revise_twice {U : Type} [CommRing U]
    (f : R →+* S) (g : S →+* U) (z : Script R) :
    revise g (revise f z) = revise (g.comp f) z := by
  ext x
  rfl

variable {J : Type}

/-- Operator on sheets. -/
abbrev sound : Script R →ₐ[R] Module.End R (Sheet m J R) :=
  (raw R (Strip m J R)).ρ.asAlgebraHom

theorem sound_of (g : GLAd) (x : Sheet m J R) :
    sound (of R _ g) x = shift g x := by
  rw [sound, Representation.asAlgebraHom_of]; rfl

theorem changeBy_sound (f : R →+* S) (z : Script R) (x : Sheet m J R) :
    changeBy f (sound z x) = sound (revise f z) (changeBy f x) := by
  induction z using MonoidAlgebra.induction_on with
  | of => rw [sound_of, revise_of, sound_of]; rfl
  | add z w ih ih' =>
      simp only [map_add, LinearMap.add_apply, ih, ih']
  | smul c z ih =>
      rw [map_smul, LinearMap.smul_apply, map_smulₛₗ, ih, revise_smul, map_smul, LinearMap.smul_apply]

theorem sound_coord_congr {m' : ℕ} {J' : Type}
    {x : Sheet m J R} {y : Sheet m' J' R} {r c r' c'}
    (h : ∀ a, x a r c = y a r' c')
    (z : Script R) (a) :
    sound z x a r c = sound z y a r' c' := by
  induction z using MonoidAlgebra.induction_on with
  | of => rw [sound_of, sound_of]; exact h _
  | add z w ih ih' => simp only [map_add, LinearMap.add_apply, Pi.add_apply, ih, ih']
  | smul c z ih => simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, ih]

theorem lift_script {z : Script ℂ} (hz : z ∈ Weight.moves p) :
    ∃ y : Script (OBar p), revise (oToC p) y = z := by
  choose c hc using fun g => (hz.2 g).exists_oToC
  refine ⟨∑ g ∈ z.coeff.support, MonoidAlgebra.single g (c g), ?_⟩
  simp only [map_sum, revise_single, hc]
  exact sum_coeff_single z

variable (E : EichlerMap p m i)

theorem sound_atom {z : Script ℂ} (hz : z ∈ Weight.tame p) {f : NF m} {d}
    (x : J → (form i f).gl) :
    sound z (atom E f d x) = atom E f d (Weight.act (form i f).gl z ∘ x) := by
  rw [← sum_coeff_single z, Finsupp.sum, map_sum, map_sum, LinearMap.sum_apply]
  have s : ∀ (u : Finset GLAd) (w : GLAd → Module.End ℂ (form i f).gl),
      ((∑ g ∈ u, w g : Module.End ℂ (form i f).gl) ∘ x) = ∑ g ∈ u, w g ∘ x :=
    fun _ _ => funext fun _ => by
      rw [Function.comp_apply, LinearMap.sum_apply, Finset.sum_apply]; rfl
  rw [s,map_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have ht : g p = 1 := by_contra fun h => Finsupp.mem_support_iff.mp hg (hz g h)
  rw [sound, Weight.act, Representation.asAlgebraHom_single,
    Representation.asAlgebraHom_single, LinearMap.smul_apply]
  change z.coeff g • shift g (atom E f d x) = _
  rw [shift_atom E ht, ← map_smul]
  rfl

variable {ρ : Res p} {s : Signs}

/-! ## Smallness -/

variable {H : Subgroup GLAd}

/-- Vanishes on packets of weight two with level H. -/
def Mute (ρ : Res p) (H : Subgroup GLAd) (z : Script ℂ) : Prop :=
  ∀ g : NF 0, (form 0 g).Residual ρ → ∀ v ∈ (form 0 g).gl.Fixed H,
    Weight.act (form 0 g).gl z v = 0

theorem cols_fixed {π : Rep.{0} R GLAd} {t : Test R GLAd} {x}
    (hx : t.AreColumns π x) (c) : x c ∈ π.Fixed t.ker := by
  obtain ⟨a,rfl⟩ := (t.areColumns_iff _).mp hx
  exact t.hom_mem_fixed a _

variable [Packets]

theorem mute_zero (low : EichlerMap p 0 0)
    (ho : H.IsCO) {z : Script ℂ} (hz : z ∈ Weight.tame p) (hm : Mute ρ H z)
    {x} (hx : x ∈ clean low ρ 0 (baseTest p ho)) :
    sound z x = 0 := by
  apply clean_induction low x hx (P := fun y => sound z y = 0)
  · exact map_zero _
  · exact fun v w hv hw => by rw [map_add, hv, hw, add_zero]
  · intro g hg d v hv
    have h : Weight.act (form 0 g).gl z ∘ v = 0 := by
      funext c
      have hc := cols_fixed hv.cols c
      rw [triv_map_ker] at hc
      exact hm g hg _ hc
    rw [sound_atom low hz,h,map_zero]

variable [GLq.Hecke] [FrobeniusDensity] [SymbolLifting]

variable [EichlerInjection]

/-- Weight transfer applied to operator smallness. -/
theorem mute_small {t : Test (OBar p) GLAd}
    (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s)
    {x : Sheet m t.IX (OBar p)}
    (hx : changeBy (oToC p) x ∈ clean E ρ s (t.map (oToC p)))
    (ho : H.IsCO) (le : H ≤ t.ker) {b} (hd : H ≤ Kp (p.val ^ b))
    {z : Script (OBar p)}
    (hz : revise (oToC p) z ∈ Weight.tame p)
    (hm : Mute ρ H (revise (oToC p) z)) (k : Coord m t.IX) :
    (p.val : OBar p)^b ∣ k.get (sound z x) := by
  obtain ⟨low⟩ := EichlerInjection.exists_map p 0 0
  let f := Ideal.Quotient.mk (Ideal.span {(p.val : OBar p)^b})
  obtain ⟨y,hy,hc⟩ := transfer E low ht hρ h hx ho le hd f Ideal.Quotient.mk_surjective
    (by rw [← map_natCast f, ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    k.2.1 k.2.2
  have ym : sound z y = 0 := changeBy_injective (oToC_injective p)
    (by rw [map_zero, changeBy_sound, mute_zero low ho hz hm hy])
  have hxy := sound_coord_congr (x := changeBy f x) (y := changeBy f y)
    (r := k.2.1) (c := k.2.2) (r' := 0) (c' := 0) hc (revise f z) k.1
  rw [← changeBy_sound, ← changeBy_sound, ym, map_zero] at hxy
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hxy)

/-- Eigenvalue version. -/
theorem mute_eigen {t : Test (OBar p) GLAd}
    (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s)
    {x} (hx : x ∈ clean E ρ s (t.map (oToC p))) (hne : x ≠ 0)
    (ho : H.IsCO) (le : H ≤ t.ker) {b} (hd : H ≤ Kp (p.val ^ b))
    {z : Script ℂ} (hz : z ∈ Weight.moves p) (hm : Mute ρ H z)
    {c : ℂ} (hc : sound z x = c • x) :
    pnorm p c ≤ (p.val : ℝ)⁻¹ ^ b := by
  obtain ⟨a,-,y,ey,k,hk⟩ := normalize_sheet (hk := Signed_le ht) (clean_le E hx) hne
  obtain ⟨w,rfl⟩ := lift_script hz
  have hdvd := mute_small E ht hρ h (x := y)
    (ey.symm ▸ Submodule.smul_mem _ a hx) ho le hd hz.1 hm k
  have e : oToC p (k.get (sound w y)) = c := by
    rw [← Coord.get_map, changeBy_sound, ey, map_smul, hc, smul_comm,
      ← ey, map_smul, Coord.get_map, hk, map_one, smul_eq_mul, mul_one]
  rw [dvd_iff_norm_le,norm_pow,norm_p_integers] at hdvd
  rwa [← e,pnorm_oToC]

theorem assemblyStepLattice : Weight.Lattice where
  small := by
    rintro p ρ ⟨m,i,f⟩ hρ he b hb H ho hd z hz hm x hne hx c hc
    let t := Test.triv (OBar p) ho
    have ht : Signed p t 0 :=
      signed_zero (hd.trans (Kp_anti _ (pow_dvd_pow _ hb)))
    let u := t.map (oToC p)
    let v : u.IX → (form i f).gl := fun _ => x
    have hv : Allowed p 0 u (form i f) v := by
      refine ⟨?_, by simp⟩
      intro g j
      have gg : g.val ∈ u.ker := (triv_map_ker ho (oToC p)).symm ▸ g.prop
      obtain ⟨_,e⟩ := u.mem_ker.mp gg
      rw [show u.ρ g = 1 from e]
      rw [Fintype.sum_eq_single j, Matrix.one_apply_eq, one_smul]
      · exact (Rep.mem_Fixed _).mp hx _ g.prop
      · intro k hk; rw [Matrix.one_apply_ne hk,zero_smul]
    obtain ⟨high⟩ := EichlerInjection.exists_map p m i
    refine mute_eigen high ht hρ (tuned_zero _) (atom_clean high (d := 0) he hv) ?_
      ho (Test.triv_ker ho).ge hd hz hm ?_
    · exact fun heq => hne (congrFun
        (atom_injective high (heq.trans (map_zero (atom high f 0)).symm)) (0 : Fin 1))
    rw [sound_atom high hz.1, ← map_smul]
    exact congrArg _ (funext fun _ => hc)

/-! ## Detection -/

section
omit [GLq.Hecke] [FrobeniusDensity] [SymbolLifting] [EichlerInjection]

theorem occurs {t : Test ℂ GLAd} {x} (hx : x ∈ clean E ρ s t) (hne : x ≠ 0) :
    ∃ f : NF m, (form i f).Residual ρ ∧ 0 < t.mult (form i f).gl := by
  obtain ⟨v,rfl⟩ := hx
  have hv : v ≠ 0 := by rintro rfl; exact hne (map_zero _)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  refine ⟨k.1.val,k.1.prop.2,?_⟩
  have := t.finiteHom (form i k.1.val).gl_ai.adm
  exact Module.finrank_pos_iff.mpr ⟨(v k).val,0,fun h => hk (Subtype.ext h)⟩

omit [Packets] in
theorem columns_in {cs : ℤ_[p] →+* R}
    {t : Test R GLAd} {hk : t.H ≤ K} {x : t.IX → Ind → R}
    (hs : ∀ i, IsSymbol (x i))
    (hc : t.AreColumns (raw _ _) x) :
    (fun a _ c => x c a) ∈ sheets p 0 0 cs t hk := by
  constructor
  · exact ⟨⟨fun a b g => funext fun _ => funext fun c => (hs c).mul a b g⟩,
      fun a g e => funext fun _ => funext fun c => (hs c).upper a g e⟩
  intro a b g
  rw [ww_zero_zero]
  funext _ c
  rw [Function.comp_apply, Test.cotest_inv_apply]
  have := congrFun (hc g c) (a,b)
  rw [Finset.sum_apply] at this
  exact this

omit [Packets] in
theorem primary_cols {x : J → Ind → R}
    (he : ∀ᶠ a in observe s, ∀ c, a.move R (x c) = (a.center ρ s : R) • x c) :
    (fun b _ c => x c b) ∈ primary ρ s R (Strip m J R) := by
  apply primary_of_eigen
  filter_upwards [he] with a ha
  funext b r c
  let f : Strip m J R →ₗ[R] R :=
    { toFun := fun v => v r c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact congrFun ((a.map_move R R f (fun b _ c => x c b)).trans (ha c)) b

end

theorem assemblyStepDetection : Detection where
  detect := by
    intro p ρ t ht hρ x hx hs hc he
    obtain ⟨low⟩ := EichlerInjection.exists_map p 0 0
    suffices hp : (fun b _ c => x c b) ∈ primary ρ 0 (kBar p) (Strip 0 t.IX (kBar p)) by
      obtain ⟨y,-,ey,hy⟩ := liftBar low (signed_zero ht)
        (hk := Signed_le (signed_zero ht)) hρ (tuned_zero _)
        (IsLocalRing.residue _) IsLocalRing.residue_surjective
        (show (fun b _ c => x c b) ∈ _ from ⟨columns_in hs hc,hp⟩)
      refine occurs low hy ?_
      intro hz
      have hz' : y = 0 := changeBy_injective (oToC_injective p) (hz.trans (map_zero _).symm)
      refine hx (funext fun c => funext fun b => ?_)
      have hbc : IsLocalRing.residue (OBar p) (y b 0 c) = x c b :=
        congrFun (congrFun (congrFun ey b) 0) c
      rw [hz'] at hbc
      change IsLocalRing.residue (OBar p) 0 = x c b at hbc
      exact hbc.symm.trans (map_zero _)
    apply primary_cols
    refine observe_iff.mpr ⟨?_,?_,by simp⟩
    · filter_upwards [he] with q hq c
      rw [Spot.center, Int.cast_natCast]
      rw [← map_natCast (algebraMap (ZMod p) (kBar p)), ZMod.natCast_zmod_val, ← GR.tr_map]
      exact (hq c).1
    · filter_upwards [he] with q hq c
      rw [Spot.center, Int.cast_one, one_smul]
      exact (hq c).2

end OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse
