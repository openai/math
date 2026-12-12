module

public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Quadratic
import OAI.NumberTheory.Transcendence.MixedTate.AV.XPeriods
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Sign
public import OAI.NumberTheory.Transcendence.MixedTate.Twists.ECTrace
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerGood
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.AVRanks
import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtractB
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ConjJump
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchProjective

/-!
# Adapted bases for elliptic periods

Take frames on H¹ with first de Rham basis element holomorphic.
Its Betti column v gives a match for the system with prescribed
traces. We also control v under quadratic twist: up to a rational
change of basis v is scaled by an algebraic number, real or pure
imaginary as appropriate. This is proved via de Rham compatibility
with conjugation on qbar.
-/

@[expose] public section
noncomputable section

open Module Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Cell Groups MumfordTate MumfordTate.CForms Geo Modularity

structure Adapted (E : EC ℚ) where
  r : (single E.scheme).Frames (algebraMap ℚ ℂ) 1 (Fin 2)
  hod : r.d 0 ∈ (single E.scheme).FD 1 1

namespace Adapted
variable {E : EC ℚ}

section
variable [Mixed] [AGp.ExpTheory] {k : Type} [Field k]

lemma finrank_FD (E : EC k) (s : k →+* ℂ) :
    finrank k ((single E.scheme).FD 1 1) = 1 := by
  rw [← ((single E.scheme).isBC_periodF s 1 1).finrank_eq]
  exact (E.av.finrank_F_one s).trans E.dim_agp

lemma nonempty (E : EC ℚ) : Nonempty (Adapted E) := by
  obtain ⟨m,⟨r⟩⟩ := exists_frames (single E.scheme) (algebraMap ℚ ℂ) 1
  have h := E.av.card_cohFrames _ r
  rw [Fintype.card_fin, E.dim_agp, mul_one] at h
  subst m
  have h := finrank_FD E (algebraMap ℚ ℂ)
  obtain ⟨x,hx,hne⟩ := ((single E.scheme).FD 1 1).ne_bot_iff.mp (by
    intro e; rw [e, finrank_bot] at h; cases h)
  have hi : LinearIndepOn ℚ id {x} := (linearIndepOn_singleton_iff ℚ).mpr hne
  let b := Basis.extend hi
  let d := b.reindex (b.indexEquiv r.d)
  have hmem : x ∈ Set.range d := by
    rw [Basis.range_reindex, Basis.range_extend]
    exact Basis.subset_extend hi rfl
  obtain ⟨i,hi⟩ := hmem
  exact ⟨⟨⟨r.b,d.reindex (Equiv.swap 0 i)⟩, by simpa [hi]⟩⟩

end

variable (U : Adapted E)

def v : Fin 2 → ℂ := (U.r.period⁻¹).val.col 0

lemma B_v [Mixed] :
    U.r.B U.v = (single E.scheme).period (algebraMap ℚ ℂ) 1 (U.r.d 0) := by
  rw [v, ← mulVec_single_one, Frames.B_period_inv, Frames.D_single]; rfl

lemma v_ne : U.v ≠ 0 := by
  rw [v, ← mulVec_single_one]
  intro e
  simpa using congrFun (minj_gl _ (e.trans (mulVec_zero _).symm)) 0

section
variable [Mixed] [ConjJump] [FrameMixed]

lemma hol (pp : Deep.PP) : Hol (U.r.sys pp ⊥) U.v := by
  have h : U.v ∈ (U.r.arch ⊥).hodgePiece id (1,0) := by
    rw [Frames.arch_piece_top, Frames.mem_F, U.B_v]
    exact (single E.scheme).period_mem_F _ _ U.hod
  refine ⟨U.v_ne, ConjJump.rat U.r (Subsingleton.elim ..), ?_, ?_, ?_⟩
  · intro σ
    have e : ((U.r.sys pp ⊥).jump σ) * twist σ U.r.period⁻¹ = U.r.period⁻¹ := by
      rw [RSys.jump, Frames.sys_P, twist_inv, mul_inv_cancel_right]
    exact congrArg (fun g => g.val.col 0) e
  · intro t
    have e := RSys.mem_hodgePiece.mp h t
    rw [hodgeChar_apply, zpow_one, zpow_zero, mul_one] at e
    exact e
  · intro t
    have h' : star U.v ∈ (U.r.arch ⊥).hodgePiece id ((1,0) : ℤ × ℤ).swap := by
      rw [← Frames.arch_piece_conj, mem_conjSub, star_star]
      exact h
    have e := RSys.mem_hodgePiece.mp h' t
    rw [hodgeChar_apply, Prod.swap_prod_mk, zpow_zero, zpow_one, one_mul] at e
    exact e

lemma matches_coeff [ECTrace] (eu : EC.EulerGoodTheory) (pp : Deep.PP) :
    Matches (U.r.sys pp ⊥) U.v (coeff E) := by
  obtain ⟨c,hc⟩ := mulVec_injective_iff_isUnit.mp (U.hol pp).injective
  refine ⟨U.hol pp, ?_, ?_⟩ <;> rw [← hc]
  · exact fun ℓ σ => ⟨(c⁻¹).val * _, (Units.mul_inv_cancel_left _ _).symm⟩
  intro ℓ
  filter_upwards [eu E, ECTrace.trace pp E U.r ℓ] with p hp tr
  intro i σ h m hm
  rw [← Units.inv_mul_cancel_left c m, ← hm, trace_mul_comm, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one, tr i σ h, coeff, hp.2]

end

/-! ## Transport under quadratic twist -/

open AlgebraicGeometry CategoryTheory
open scoped ComplexConjugate

local notation "Q" => algebraMap ℚ qbar
local notation "s" => algebraMap qbar ℂ
abbrev obj (E : EC ℚ) := single (geo E).agp.alg

abbrev base (E : EC ℚ) : Along (obj E) (single E.agp.alg) (Sp.map Q) :=
  Along.singleCart (E.cartTo Q (show E.map Q = geo E from rfl)).alg

abbrev act (E : EC ℚ) (σ : qbar →+* qbar) :
    Along (obj E) (obj E) (Sp.map σ) :=
  Along.singleCart ((geo E).cartTo σ (geo_map E σ)).alg

private lemma single_congr {S T : Scheme} {u : S ⟶ T} {X : SFT S} {Y : SFT T}
    {f g : X.X ⟶ Y.X} {hf hg} (h : f = g) :
    Along.single u f hf = Along.single u g hg := by subst g; rfl

private lemma carts {S T : Scheme.{0}} {U : AGp S} {V : AGp T} {u : S ⟶ S} {v w : S ⟶ T}
    (f : AGp.Cart u U U) (g : AGp.Cart v U V) (e : u ≫ v = v)
    (d : u ≫ v = w) (p : v = w) (h : (f.comp g).cast d = g.cast p) :
    (Along.singleCart f.alg).comp' (Along.singleCart g.alg) v e =
      Along.singleCart g.alg := by
  rewrite [Along.singleCart, Along.singleCart, Along.single_comp']
  exact single_congr (congrArg (fun c => c.alg.hom) h)

lemma act_comp (E : EC ℚ) (σ)
    (e : Sp.map σ ≫ Sp.map Q = Sp.map Q) :
    (act E σ).comp' (base E) _ e = base E := by
  exact carts _ _ e _ _ ((E.cartTo_comp Q σ
    (show E.map Q = geo E from rfl) (geo_map E σ)).symm.trans
      (E.cartTo_congr _ (Subsingleton.elim _ Q)))

variable [Mixed]

def lifted : (obj E).Frames s 1 (Fin 2) :=
  U.r.along (f := base E) (Along.isCart_singleCart _) (Subsingleton.elim ..)

lemma lifted_period : U.lifted.period = U.r.period :=
  Frames.along_period ..

lemma act_lifted (σ) :
    (act E σ).pullD 1 (U.lifted.d 0) = U.lifted.d 0 := by
  have e : Sp.map σ ≫ Sp.map Q = Sp.map Q := by
    rw [← Sp.map_comp, Subsingleton.elim (σ.comp Q) Q]
  rw [lifted, Frames.along_d, ← Along.pullD_comp' _ _ Q e, act_comp]

variable {E' : EC ℚ} (V : Adapted E')

abbrev mor (f : (geo E').Iso (geo E)) : obj E' ⟶ obj E :=
  singleMap f.agp.hom.alg

section Scalar

variable (f : (geo E').Iso (geo E))

lemma pull_gal {c : qbar}
    (hc : pullD 1 (mor f) (U.lifted.d 0) = c • V.lifted.d 0) (σ) :
    pullD 1 (mor (f.mapTo σ (geo_map E' σ) (geo_map E σ))) (U.lifted.d 0) =
      σ c • V.lifted.d 0 := by
  have h : (act E' σ).Comm (act E σ) (mor (f.mapTo ..)) (mor f) :=
    Along.comm_singleCart (f.agp_comm_to σ ..)
  rw [← U.act_lifted σ, h.pullD, hc, map_smulₛₗ, V.act_lifted]

lemma mem_FD : U.lifted.d 0 ∈ (obj E).FD 1 1 := by
  rw [lifted,Frames.along_d]
  exact Along.pullD_mem_FD _ U.hod

variable [AGp.ExpTheory]

lemma scalar :
    ∃ c : qbar, c ≠ 0 ∧ pullD 1 (mor f) (U.lifted.d 0) = c • V.lifted.d 0 := by
  let x : (obj E').FD 1 1 := ⟨_,V.mem_FD⟩
  let y : (obj E').FD 1 1 := ⟨_,pullD_mem_FD (mor f) U.mem_FD⟩
  have : y ∈ Submodule.span qbar {x} := by
    have hx : x ≠ 0 := fun e => V.lifted.d.ne_zero 0 (congrArg Subtype.val e)
    rw [(finrank_eq_one_iff_of_nonzero x hx).mp (finrank_FD (geo E') s)]
    trivial
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp this
  refine ⟨c,?_,congrArg Subtype.val hc.symm⟩
  intro h
  rw [h,zero_smul] at hc
  exact U.lifted.d.ne_zero 0 ((pullD_bijective_of_isIso 1 (mor f)).1
    ((congrArg Subtype.val hc.symm).trans (map_zero _).symm))

lemma pull_neg (x) :
    pullD 1 (mor (f.trans (geo E).negIso)) x = -pullD 1 (mor f) x := by
  have := (geo E).av.connected (Sp.pt s)
  have := (geo E').av.connected (Sp.pt s)
  let m (g : (geo E').agp ⟶ (geo E).agp) := pullD 1 (singleMap g.alg) x
  have add : ∀ a b, m (a + b) = m a + m b :=
    fun a b => AGp.pullD_single_add s a b x
  change m (f.trans _).agp.hom = -m _
  rw [EC.Iso.trans_agp, Iso.trans_hom, EC.negIso_agp_hom, Preadditive.comp_neg,
    Category.comp_id]
  exact map_neg (AddMonoidHom.mk' m add) _

end Scalar

def κ : Gal(↥qbar/ℚ) :=
  AlgEquiv.restrictNormal (Complex.conjAe.restrictScalars ℚ) _

omit [Mixed] in
lemma κ_apply (x) : s (κ x) = conj (s x) :=
  AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) _ _

omit [Mixed] in
lemma κ_fixed_iff {d : qbar} {D : ℤ} (h : d^2 = D) :
    κ d = d ↔ 0 ≤ D := by
  rw [← (s).injective.eq_iff, κ_apply, Complex.conj_eq_iff_im]
  have h : s d * s d = (D : ℂ) := by rw [← sq, ← map_pow, h, map_intCast]
  constructor
  · intro e
    have hh := congrArg Complex.re h
    rw [Complex.mul_re, e, zero_mul, sub_zero, Complex.intCast_re] at hh
    have : 0 ≤ (D : ℝ) := hh ▸ mul_self_nonneg _
    exact_mod_cast this
  · intro hD
    have e : s d ^ 2 = ((Real.sqrt D : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_intCast, sq, h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h <;> simp [h]

lemma scalar_sign [AGp.ExpTheory] {D : ℤ} (h : Quadratic E E' D) :
    ∃ (f : (geo E').Iso (geo E)) (c : qbar), c ≠ 0 ∧
      pullD 1 (mor f) (U.lifted.d 0) = c • V.lifted.d 0 ∧
      (D.sign : ℂ) * conj (s c) = s c := by
  obtain ⟨hD,d,hd,f,hf⟩ := h
  obtain ⟨c,hne,hc⟩ := scalar U V f
  refine ⟨f,c,hne,hc,?_⟩
  rw [← κ_apply, ← map_intCast (s), ← map_mul]
  apply congrArg (⇑(s))
  apply smul_left_injective _ (V.lifted.d.ne_zero 0)
  change (_ * κ.toRingHom c) • _ = c • _
  rw [mul_smul, ← pull_gal U V f hc]
  rcases lt_or_gt_of_ne hD with hn|hp
  · have e : f.mapTo _ (geo_map E' κ.toRingHom) (geo_map E _) =
        f.trans (geo E).negIso :=
      EC.Iso.ext ((f.mapTo_c ..).trans ((hf κ).2 (mt (κ_fixed_iff hd).mp hn.not_ge)))
    rw [e, pull_neg, hc, Int.sign_eq_neg_one_of_neg hn, Int.cast_neg, Int.cast_one,
      neg_one_smul, neg_neg]
  · have e : f.mapTo _ (geo_map E' κ.toRingHom) (geo_map E _) = f :=
      EC.Iso.ext ((f.mapTo_c ..).trans ((hf κ).1 ((κ_fixed_iff hd).mpr hp.le)))
    rw [e, hc, Int.sign_eq_one_of_pos hp, Int.cast_one, one_smul]

lemma lifted_mulVec : U.lifted.period.val *ᵥ U.v = Pi.single 0 1 := by
  rw [lifted_period, v, ← mulVec_single_one, mulVec_mulVec, Units.mul_inv, one_mulVec]

lemma period_scalar (g : obj E' ⟶ obj E) (c : qbar)
    (h : pullD 1 g (U.lifted.d 0) = c • V.lifted.d 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℚ, M.map (algebraMap ℚ ℂ) *ᵥ U.v = s c • V.v := by
  suffices pullMat s g U.lifted.b V.lifted.b *ᵥ U.v = s c • V.v from ⟨_,this⟩
  apply minj_gl V.lifted.period
  rw [mulVec_mulVec, ← Frames.period_pull, ← mulVec_mulVec, mulVec_smul,
    lifted_mulVec, lifted_mulVec, mulVec_single_one]
  funext i
  simp [LinearMap.toMatrixOver, LinearMap.toMatrix_apply, h, Finsupp.single_apply,
    Pi.single_apply, eq_comm]
  split <;> rfl

theorem twist [AGp.ExpTheory] {D : ℤ} (h : Quadratic E E' D) :
    line V.v 1 ≤ line U.v D.sign := by
  obtain ⟨f,c,hne,hc,hc'⟩ := U.scalar_sign V h
  obtain ⟨M,hM⟩ := U.period_scalar V _ c hc
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e : c • (V.v i + (1 : ℤ) * conj (V.v i)) =
      ∑ j, (M i j : ℂ) * (U.v j + D.sign * conj (U.v j)) := by
    change s c * _ = _
    have a : s c * V.v i = ∑ j, (M i j : ℂ) * U.v j := congrFun hM.symm i
    rw [Int.cast_one, one_mul, mul_add, a, ← hc', mul_assoc, ← map_mul, a, map_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_mul, map_ratCast, mul_left_comm, ← mul_add]
  beta_reduce
  rw [← inv_smul_smul₀ hne (_+_), e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_)
  exact fun j _ => Submodule.smul_mem _ (⟨M i j,qbar.algebraMap_mem _⟩ : qbar)
    (Submodule.subset_span ⟨j,rfl⟩)

end Adapted
end OAI.NumberTheory.Transcendence.MixedTate.Twists
