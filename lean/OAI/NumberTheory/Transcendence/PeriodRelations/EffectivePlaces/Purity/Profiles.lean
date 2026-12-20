module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Duality
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Hyperplane
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm
public import OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.Finite
public import OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.Points

import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Frobenius
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Components
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat

/-!
# Profiles of Frobenius

Eventual symmetries, trace, projective profiles.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

open Filter

attribute [local instance] FrobeniusProfile.finite

variable {k : Type} [Field k]
variable (H : Coh.{u} k ℂ) [FrobeniusProfile H]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [FFAlg k]
variable {X Y : SchFT k} {d n : ℕ} {i : ℤ}

abbrev view (X : SchFT k) [IsProjective X.π] (n : ℕ) : Profile :=
  profile H (p^n) (highFrob p X n)

omit [FFAlg k] in
lemma high_vanish (hx : Face X d) (hi : 2*d < i) : Subsingleton (H.g X i) :=
  let ⟨_,_,S⟩ := FrobeniusProfile.strong (H:=H)
  S.toTheory.high hx.sp hx.dim hi

omit [FrobeniusProfile H] in
lemma hyper {c : H.C1} (S : H.BundleFormula c SP) (hx : SP X)
    {ι : Type} [Finite ι] (f : X.X ⟶ PSpace ι) :
    let x := c X (f.lineMap (PSpace.O1 _))
    ∀ᶠ n in highly, ∀ j : ℕ, H.pull (highFrob p X n) (2*j)
      (H.pow X x j (mul_comm _ _)) = (((p^n : ℕ) : ℂ)^j) • H.pow X x j (mul_comm _ _) := by
  have := Spread.isFP_PSpace ι
  filter_upwards [highFrob_line (p:=p) f (PSpace.O1 _)] with n e j
  rw [S.pull_pow hx hx,S.pull hx hx,e,S.c_pow hx]
  apply H.incl_injective
  rw [H.incl_pow, map_smul, map_smul, H.incl_pow, smul_pow]

private lemma top_conn (hx : Face X d) (conn : ConnectedSpace X.X) :
    ∀ᶠ n in highly, ∀ x, H.pull (highFrob p X n) (2*d) x = (((p^n : ℕ) : ℂ)^d) • x := by
  have := hx.sp.sqp.2
  obtain ⟨c,t,S⟩ := FrobeniusProfile.strong (H:=H)
  obtain ⟨ι,_,f,hf⟩ := IsQuasiProjective.embedding (f:=X.π)
  let L := f.lineMap (PSpace.O1 _)
  let s := t X ∘ₗ H.incl X (2*d)
  let y := H.pow X (c X L) d (mul_comm _ _)
  have hy : s y ≠ 0 := by
    obtain ⟨n,hn,e⟩ := S.hyper_pow hx.sp conn hx.dim L ⟨ι,inferInstance,f,hf,by rfl⟩
    rw [LinearMap.comp_apply, H.incl_pow, ← Coh.cTotal, e]
    exact Nat.cast_ne_zero.mpr hn.ne'
  filter_upwards [hyper H p S.toBundleFormula hx.sp f] with n hn x
  have : x = (s x / s y) • y := (S.toTheory.trace_top hx.sp conn hx.dim).1
    (show s x = _ from (by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy] : s x = s _))
  rw [this,map_smul,hn d,smul_comm]

lemma top_scale (hx : Face X d) :
    ∀ᶠ n in highly, ∀ x, H.pull (highFrob p X n) (2*d) x = (((p^n : ℕ) : ℂ)^d) • x := by
  obtain ⟨c,t,S⟩ := FrobeniusProfile.strong (H:=H)
  let a := hx.sp.parts
  have hi (i) : Face (a.U i) d := ⟨a.good i, dim_of_open hx.dim (a.f i)⟩
  filter_upwards [eventually_all.mpr (fun i => top_conn H p (hi i) inferInstance),
    eventually_all.mpr (fun i => highFrob_nat p (a.f i))] with n h k x
  apply (S.partition hx.sp a.good a.f a.part _).1
  funext i
  dsimp only
  rw [map_smul, ← LinearMap.comp_apply, intertwine H (k i), LinearMap.comp_apply, h]

structure Firm (d : ℕ) (V : Profile) : Prop where
  symm : Symm d V
  regular (i : ℤ) : (pc i V).coeff 0 = 0

lemma qpos (n : ℕ) : 0 < p ^ n := pow_pos (Fact.out (p := p.Prime)).pos n

lemma view_firm [IsProjective X.π] (hx : Face X d) :
    ∀ᶠ n in highly, Firm d (view H p X n) := by
  obtain ⟨c,t,S⟩ := FrobeniusProfile.strong (H:=H)
  filter_upwards [top_scale H p hx] with n h
  suffices ∀ i, dual (pc i (view H p X n)) = pc (2*d-i) (view H p X n) ∧
      (pc i (view H p X n)).coeff 0 = 0 from ⟨fun i => (this i).1, fun i => (this i).2⟩
  intro i
  rw [spectrum, spectrum, ← specCycle_smul, ← specCycle_smul]
  have e : i+(2*d-i)=2*d := by omega
  refine spec_perfect _ (S.toDuality.perfect_g hx.sp hx.dim e) ?_
  intro x y
  simp only [LinearMap.compr₂_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  congr 2
  rw [map_smul, map_smul, LinearMap.smul_apply, ← S.pull_cup hx.sp hx.sp, h,
    smul_smul, ← mul_inv_rev, ← Deep.Weil.amp_add, e, ← zpow_natCast,
    ← Deep.Weil.amp_twice (qpos p n), inv_smul_smul₀ (Deep.Weil.amp_ne _ _)]

omit [FFAlg k] [CharP k p] in
lemma fixed_count [IsProjective X.π] [IsAlgClosed k] [FixedPointThm.{u}]
    (hx : Face X d) {f : End X} (hf : IsFrob p n f) (hn : 0 < n) (m : ℕ) (hm : 0 < m) :
    count (p^n) m (profile H (p^n) f) = Nat.card (FrobFixed.Fixed (f^m)) := by
  obtain ⟨_,_,S⟩ := FrobeniusProfile.strong (H:=H)
  let e : ℕ ↪ ℤ := ⟨Nat.cast,Nat.cast_injective⟩
  rw [count_profile H _ _ _ ((Finset.range (2*d+1)).map e), Finset.sum_map]
  · rw [← FrobFixed.trace S hx.sp hx.dim (hf.pow m) (mul_pos hn hm)]
    simp [e, zsmul_eq_mul]
  · intro i hi
    by_cases lo : i < 0
    · exact FrobeniusProfile.neg _ lo
    exact high_vanish H hx (by
      by_contra hi'
      exact hi (Finset.mem_map.mpr
        ⟨i.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩))

/-- Number of fixed points of a high Frobenius. -/
def fixes (X : SchFT k) (n : ℕ) : ℕ := Nat.card (FrobFixed.Fixed (highFrob p X n))

lemma view_count [IsProjective X.π] [IsAlgClosed k] [FixedPointThm.{u}] (hx : Face X d) :
    ∀ᶠ n in highly, ∀ m : ℕ, 0 < m →
      count (p^n) m (view H p X n) = fixes p X (n*m) := by
  filter_upwards [highFrob_isFrob p X,highFrob_pow p X, highly_pos] with n hf h hn m hm
  rw [fixes,h]
  exact fixed_count H p hx hf hn m hm

section
variable [IsProjective X.π] [IsProjective Y.π]

lemma view_iso (e : X ≅ Y) :
    ∀ᶠ n in highly, view H p X n = view H p Y n := by
  filter_upwards [highFrob_nat p e.hom] with n h
  apply pc_ext; intro i
  refine (spectrum_eq H _ h ?_).symm
  let r : H.g Y i ≃ H.g X i :=
    ⟨H.pull e.hom i, H.pull e.inv i, by
      intro x
      rw [← LinearMap.comp_apply, ← pull_comp, e.inv_hom_id, pull_id]; rfl,
    by
      intro x
      rw [← LinearMap.comp_apply, ← pull_comp, e.hom_inv_id, pull_id]; rfl⟩
  exact r.bijective

lemma view_mul [IsProjective (X.prod Y).π] (hx : SP X) (hy : SP Y) :
    ∀ᶠ n in highly, view H p (X.prod Y) n = view H p X n * view H p Y n := by
  filter_upwards [highFrob_nat p (fst X Y),highFrob_nat p (snd X Y)] with n hf hs
  unfold view
  rw [← profile_mul H hx hy]
  exact congrArg _ (prod_ext (by rw [hf,prodMap_fst]) (by rw [hs,prodMap_snd]))

end

abbrev plane (k : Type) [Field k] (d : ℕ) : SchFT k :=
  CycleClass.P k (Fin (d+1))

lemma plane_view (d : ℕ) :
    ∀ᶠ n in highly, IsProj d (view H p (plane k d) n) := by
  obtain ⟨c,t,S⟩ := FrobeniusProfile.strong (H:=H)
  filter_upwards [hyper H p S.toBundleFormula (sp_P k (Fin (d+1))) Limits.prod.snd]
    with n h i
  split
  · rename_i hi
    obtain ⟨⟨j,e⟩,hi⟩ := hi
    obtain ⟨j,rfl⟩ : ∃ a : ℕ, j = a := ⟨j.toNat, by omega⟩
    obtain rfl : i = 2*j := by omega
    rw [spectrum, ← specCycle_smul]
    let X := plane k d
    let x := H.pow X (H.hyper c _) j (mul_comm _ _)
    let a := LinearMap.toSpanSingleton ℂ _ x
    have bij : Bijective a := S.toBundleFormula.power_basis S.toTheory.base (by omega) _
    have s : specCycle (1 : Module.End ℂ ℂ) = 1 := by simp [specCycle_one]
    rw [← s]
    refine (specCycle_of_bijective bij ?_).symm
    ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply,Module.End.one_apply,
      LinearMap.smul_apply]
    have e : H.pull (highFrob p X n) _ x = amp (p^n) (2*j) • x := by
      rw [Deep.Weil.amp_twice (qpos p n), zpow_natCast]; exact h j
    rw [show a 1 = x from one_smul ℂ x,e, inv_smul_smul₀ (Deep.Weil.amp_ne _ _)]
  · rename_i hi
    refine spectrum_zero _ _ _ (S.toBundleFormula.projective_zero S.toTheory.base _ _ ?_)
    rintro j hj rfl
    exact hi ⟨⟨j,by omega⟩,by omega⟩

lemma space_view (d : ℕ) (hd : 0 < d) :
    ∀ᶠ n in highly, IsProj (2*d-1) (view H p (Space k d) n) := by
  let e : Coord d ≃ Fin (2*d-1+1) := Fintype.equivOfCardEq (by
    simp [Coord]; omega)
  let f : Space k d ≅ plane k (2*d-1) := PSpace.relPerm _ e
  filter_upwards [view_iso H p f,plane_view H p (2*d-1)] with n he h
  rwa [he, show (2*d-1 : ℤ) = ((2*d-1 : ℕ) : ℤ) by omega]

section
variable (k)
omit [FFAlg k]

lemma face_proj (ι : Type) [Finite ι] :
    Face (CycleClass.P k ι) (Nat.card ι - 1) :=
  ⟨sp_P k _, Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    ⟨inferInstance,PSpace.rdim_rel⟩⟩

lemma face_plane (d : ℕ) : Face (plane k d) d := by
  simpa using face_proj k (Fin (d+1))

lemma face_space (d : ℕ) : Face (Space k d) (2*d-1) := by
  simpa [Coord,Nat.card_eq_fintype_card] using face_proj k (Coord d)

end
