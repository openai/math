module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Finite
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GlobalCorrespondence
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Result
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StExists.StAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Transports
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KChar
import OAI.NumberTheory.Langlands.EulerBridge
import OAI.NumberTheory.Langlands.ParamBlocks
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.LocalChar.LocalCharFinite
import OAI.NumberTheory.Langlands.SU2.Classification
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.SU2.Automorphism
import OAI.NumberTheory.Langlands.BZ.RankOne
import OAI.NumberTheory.Langlands.UOpsOps

/-! Recovery of the Weil complement. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open _root_.NumberField

section Line
open WeilDegree Param

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

private theorem recognizes_sp (L : Param W) (hd : L.dim = 1)
    (h : (L.sp 1).eulerRoots.sum = (q W : ℂ) ^ (-1/2 : ℂ)) : L = 1 := by
  rw [eulerRoots_sp, Nat.cast_one] at h
  have hn : (q W : ℂ) ^ (-1/2 : ℂ) ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr
    exact .inl (by exact_mod_cast q_ne_zero W)
  have hs := simple_of_dim_one hd
  have hu : L.TrivialOn (inertia W) := by
    by_contra hc
    rw [hs.fixed_eq_zero _ hc] at h
    simpa [hn] using h.symm
  rw [(L.fixed_eq_self _).mpr hu] at h
  obtain ⟨z, hz, rfl⟩ := hs.exists_unramLine hu
  rw [roots_unramLine _ hz, Multiset.map_singleton, Multiset.sum_singleton] at h
  have : z = 1 := mul_left_cancel₀ hn (h.trans (mul_one _).symm)
  rw [this, unramLine_one]

private theorem recognizes (R : Param (W × SU2)) (hd : R.dim = 2)
    (h : R.eulerRoots.sum = (q W : ℂ) ^ (-1/2 : ℂ)) {u : SU2} (hu : R.char (1, u) ≠ 2) :
    R = (1 : Param W).sp 1 := by
  obtain ⟨A, L, rfl⟩ : ∃ A L : Param W, A.sp 0 + L.sp 1 = R := by
    refine ⟨R.multSp 0, R.multSp 1, ?_⟩
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
      R.sum_range_sp_multSp 2 hd.le
  have hL : L ≠ 0 := by
    rintro rfl
    rw [zero_sp, add_zero] at hd hu
    rw [dim_sp] at hd
    apply hu
    rw [sp_zero]
    change A.char 1 = 2
    rw [char_one_group, show A.dim = 2 by omega]
    norm_num
  rw [Ne, ← dim_eq_zero_iff] at hL
  rw [dim_add, dim_sp, dim_sp] at hd
  have hA : A = 0 := (dim_eq_zero_iff A).mp (by omega)
  rw [hA, zero_sp, zero_add] at h ⊢
  rw [recognizes_sp L (by omega) h]

private theorem sp_roots :
    ((1 : Param W).sp 1).eulerRoots.sum = (q W : ℂ) ^ (-1/2 : ℂ) := by
  simp [eulerRoots_sp]

omit [WeilDegree W] in
private theorem sp_kernel (w : W) (u : SU2) :
    ((1 : Param W).sp 1).char (w, u) = 2 ↔ u = 1 := by
  rw [char_sp, char_one, Pi.one_apply, one_mul, SU2.char_sym_one]
  simp

end Line

open BZ in
private theorem rec_st₂
    [LocalReciprocityGL] (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [ScRec.Formal L] :
    localRec (st₂ L) = (1 : Param (LocalWeil L)).sp 1 := by
  have hc := LocalReciprocityGL.canonical L
  obtain ⟨r, hr, -⟩ := hc.sc
  have h : (r.equiv (UPCusp.triv L)).toParam = 1 := by
    apply (Param.sp_inj_left _ _ 0).mp
    rw [← ScRec.Formal.usc, UPCusp.toIrr_triv, ← Irr.ofChar_one,
        (ScRec.Formal.isRec r).ofChar, LocalChar.toParam_one]
  rw [hc.localRec_eq hr, st₂, ScRec.Formal.seg, ScRec.block]
  change Param.block (r.equiv (UPCusp.triv L)) 0 1 = _
  rw [Param.block_zero, h]


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalLaws K] [GenuineLocal K]
  {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v)

open LocalWeil

omit [FullLocal K] [FullLocalLaws K] [GenuineLocal K] in
private theorem injGal :
    Function.Injective fun w => P.loc.galMap (toGalois v.Comp w) :=
  P.galMap_loc_injective.comp (injective_toGalois _)

private theorem deligne_eq :
    deligne P = Set.range (fun u => P.genuineLocFin (1, u)) := by
  ext z
  constructor
  · rintro ⟨hz, -, hg⟩
    rw [← SetLike.mem_coe, ← P.range_genuineLocFin] at hz
    obtain ⟨⟨w, u⟩, rfl⟩ := hz
    rw [P.gal_genuineLocFin] at hg
    have : w = 1 := injGal P (by simpa using hg)
    exact ⟨u, by rw [this]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨P.genuineLocFin_mem _, by simp [P.time_genuineLocFin], by simp [P.gal_genuineLocFin]⟩

private noncomputable def loc (X : URep.Class (RZ K)) : Param (LocalWeil v.Comp × SU2) :=
  X.dual.toParam.comp P.genuineLocFin

private theorem loc_dim (X : URep.Class (RZ K)) : (loc P X).dim = X.dim := by
  rw [loc, Param.dim_comp, URep.Class.dim_toParam, URep.Class.dim_dual]

private theorem kernel_iff (X : URep.Class (RZ K)) (hd : X.dim = 2)
    (w : LocalWeil v.Comp) (u : SU2) :
    X.ρ (P.genuineLocFin (w, u)) = 1 ↔ (loc P X).char (w, u) = 2 := by
  rw [loc, Param.char_comp, URep.Class.char_toParam, URep.Class.char_dual]
  have h (z) : X.ρ z = 1 ↔ X.char z⁻¹ = X.dim := by
    have he : X.ρ z = 1 ↔ X.char z = X.dim := Kernel.rho_one_iff ..
    rw [he, URep.Class.char_inv]
    nth_rw 2 [← map_natCast (starRingEnd ℂ) X.dim]
    exact (starRingEnd ℂ).injective.eq_iff.symm
  rw [h, hd]
  norm_num

private theorem roots_eq (X : URep.Class (RZ K)) :
    X.dual.euler.roots v = (loc P X).eulerRoots := by
  rw [URep.Class.euler, Param.fullEuler_eq_locFamily]
  let Q := Prolong.std K (.id ℚ) v
  change (loc Q X).eulerRoots = _
  congr 1
  obtain ⟨z, h⟩ := (globalPlaces K _).conjugate_finite v P Q
  ext x
  rw [loc, loc, Param.char_comp, Param.char_comp, h, Param.char_conj]

private theorem q_eq : WeilDegree.q (LocalWeil v.Comp) = v.q := by
  rw [LocalWeil.q_eq, FinPlace.resCard_comp]

private theorem marks_iff (X : URep.Class (RZ K)) (hs : X.Simple) (hd : X.dim = 2) :
    Marks P X ↔ loc P X = (1 : Param (LocalWeil v.Comp)).sp 1 := by
  constructor
  · intro h
    obtain ⟨z, hz, hk⟩ := h.sees
    rw [deligne_eq] at hz
    obtain ⟨u, rfl⟩ := hz
    apply recognizes _ ((loc_dim P X).trans hd) _ (mt (kernel_iff P X hd 1 u).mpr hk)
    rw [← roots_eq, q_eq]
    exact h.trace
  · intro h
    refine ⟨hs, hd, ?_, ?_⟩
    · rw [deligne_eq]
      obtain ⟨u, hu⟩ := exists_ne (1 : SU2)
      refine ⟨_, ⟨u, rfl⟩, ?_⟩
      rw [Ne, kernel_iff P X hd, h, sp_kernel]
      exact hu
    · rw [roots_eq P, h, sp_roots, q_eq]

private theorem kernel (X : URep.Class (RZ K)) (h : Marks P X) (z) :
    (z ∈ P.D ∧ X.ρ z = 1) ↔ ∃ w, P.genuineLocFin (w, 1) = z := by
  have hc w u : X.ρ (P.genuineLocFin (w, u)) = 1 ↔ u = 1 := by
    rw [kernel_iff P X h.dim, (marks_iff P X h.simple h.dim).mp h, sp_kernel]
  constructor
  · rintro ⟨hz, hk⟩
    rw [← SetLike.mem_coe, ← P.range_genuineLocFin] at hz
    obtain ⟨⟨w, u⟩, rfl⟩ := hz
    obtain rfl := (hc w u).mp hk
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨P.genuineLocFin_mem _, (hc w _).mpr rfl⟩

private theorem liftSU (f : SU2 →ₜ* RZ K) (hf : Function.Injective f)
    (him : Set.range f = deligne P) :
    ∃ g : SU2 →ₜ* SU2, Function.Bijective g ∧ ∀ u, P.genuineLocFin (1, g u) = f u := by
  let d := P.genuineLocFin.comp (ContinuousMonoidHom.inr _ _)
  have hd : Function.Injective d :=
    fun _ _ h => (Prod.mk.inj (P.genuineLocFin_injective h)).2
  have hr : Set.range f = Set.range d := him.trans (deligne_eq P)
  have hl (u) : f u ∈ Set.range d := hr ▸ Set.mem_range_self _
  choose g hg using hl
  let a : SU2 →ₜ* SU2 :=
    { toFun := g
      map_one' := hd (by rw [hg, map_one, map_one])
      map_mul' := fun x y => hd (by rw [map_mul, hg, hg, hg, map_mul])
      continuous_toFun := by
        apply ((map_continuous d).isClosedEmbedding hd).isEmbedding.continuous_iff.mpr
        exact (show d ∘ g = f from funext hg) ▸ f.continuous }
  refine ⟨a, ⟨?_, ?_⟩, hg⟩
  · intro x y h
    exact hf ((hg x).symm.trans ((congrArg d h).trans (hg y)))
  · intro x
    obtain ⟨y, hy⟩ : d x ∈ Set.range f := hr.symm ▸ Set.mem_range_self _
    exact ⟨y, hd ((hg y).trans hy)⟩

theorem finiteRecovery
    [ComponentArtin K] [HasCoeff K] [HasPicard K]
    [LocalReciprocityGL] [ScRec.Formal v.Comp]
    (hfw : Forward.Result K) (hgc : GlobalCorrespondence K (.id ℚ) 2)
    (hst : StExists) :
    FiniteRecovery P where
  exists_detector := by
    obtain ⟨π, hc, hπ, -⟩ := hst.untwisted v
    have h := hfw.main (.id ℚ) π
    obtain ⟨Y, hY⟩ := exists_extended _ (h.centered hc)
    refine ⟨Y, (simple_extended Y).mp ?_, ?_, ?_⟩
    · rw [hY]
      exact h.simple
    · rw [← dim_extended, hY, h.dim]
    · rw [hY, marks_iff P _ h.simple h.dim, loc, ← hgc.finite, hπ, rec_st₂]
  kernel := kernel P
  weil X h w z := by
    rw [← and_assoc, kernel P X h]
    constructor
    · rintro rfl
      exact ⟨⟨w, rfl⟩, P.gal_genuineLocFin _⟩
    · rintro ⟨⟨w', rfl⟩, hg⟩
      rw [P.gal_genuineLocFin] at hg
      rw [show w' = w from injGal P hg]
  image := deligne_eq P
  inner f hf him := by
    obtain ⟨g, hg, h⟩ := liftSU P f hf him
    obtain ⟨a, ha⟩ := SU2.inner_of_surjective g hg.2
    refine ⟨a, isNeutral_of _ _ ?_ ?_, fun u => by rw [← ha, h]⟩
    · simp [P.time_genuineLocFin]
    · simp [P.gal_genuineLocFin]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
