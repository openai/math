module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.QuadricCount
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Pencils
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Excision
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Frobenius-profile test from pencil geometry

Main second moment construction.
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

omit [FFAlg k] in
lemma face [IsProjective X.π] [Smooth X.π]
    (h : ∀ x, X.π.rdim x = d) : Face X d :=
  ⟨⟨inferInstance,inferInstance⟩, Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr
    ⟨inferInstance,h⟩⟩

lemma view_line :
    ∀ᶠ n in highly, view H p (Line k) n = lineClass := by
  filter_upwards [plane_view H p 1] with n h
  exact h.unique isProj_lineClass

lemma view_dim_zero [IsProjective X.π] (hx : Face X 0) :
    ∀ᶠ n in highly, view H p X n = (Module.finrank ℂ (H.g X 0) : Profile) := by
  filter_upwards [top_scale H p hx] with n h
  have e : H.pull (highFrob p X n) 0 = (1 : Module.End ℂ _) := by
    simp only [pow_zero,one_smul] at h
    exact LinearMap.ext h
  apply pc_ext; intro i
  rw [← mul_one (Module.finrank ℂ (H.g X 0) : Profile),pc_natCast_mul,pc_one]
  split
  · subst i
    rw [spectrum,e,specCycle_one,Deep.Weil.amp_zero,inv_one,map_one,one_mul,mul_one]
  rw [mul_zero]
  apply spectrum_zero
  by_cases hi : i < 0
  · exact FrobeniusProfile.neg X hi
  exact high_vanish H hx (by omega)

variable (s : Setup X d)

section
variable (hx : Face X d)
include hx

lemma test_WL [IsProjective X.π] :
    ∀ᶠ n in highly, SectionWL d (view H p X n) (view H p s.Y n) := by
  have hy := face s.dimY
  have hl : Face (Line k) 1 := face_plane k 1
  have := (hx.prod hl).sp.2
  filter_upwards [view_firm H p hx,view_firm H p hy,
    view_mul H p hx.sp hl.sp, view_line H p, highFrob_nat p s.iY]
    with n X' Y' e l comm
  rw [l,mul_comm] at e
  refine ⟨X'.symm,Y'.symm,fun i hi => ?_, ?_⟩
  · obtain ⟨a,b⟩ := FrobeniusProfile.wl (H:=H) (hx.prod hl) s.iY s.cutY i (by omega)
    rw [← e]; exact (spectrum_eq H _ comm ⟨a,b (by omega)⟩).symm
  · rw [← e]
    exact spectrum_le H _ comm (FrobeniusProfile.wl (hx.prod hl) s.iY s.cutY _ (by omega)).1

variable (h₁ : s.u₁ ≫ s.iU = prodMap s.iY (𝟙 X))
  (h₂ : s.u₂ ≫ s.iU = prodMap s.iY (𝟙 X) ≫ reverse X _)
include h₁ h₂

omit [FFAlg k] in
lemma arm_inj (hi : i ≤ 2*d-1) : Injective (pairPull H s.u₁ s.u₂ i) := by
  have hl : Face (Line k) 1 := face_plane k 1
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x h
  obtain ⟨y,rfl⟩ := (FrobeniusProfile.wl (H:=H) ((hx.prod hl).prod hx) s.iU s.cutU i
    (by omega)).2 (by omega) x
  have e : y = 0 := by
    refine joint H hx.sp hl.sp (face s.dimY).sp (fun j hj => high_vanish H hl (by omega))
      d s.iY (fun _ hj => (FrobeniusProfile.wl (hx.prod hl) s.iY s.cutY _ (by omega)).1) hi y ?_ ?_
    · rw [← h₁,pull_comp]; exact congrArg Prod.fst h
    · rw [← h₂,pull_comp]; exact congrArg Prod.snd h
  rw [e,map_zero]

lemma test_arms [IsProjective X.π] [Excise H] :
    ∀ᶠ n in highly,
      let L := arms (view H p X n) (view H p s.Y n)
      let R := view H p s.Z n
      (∀ i < 2*(d : ℤ)-1, pc i L = pc i R) ∧ pc (2*d-1) L ≤ pc (2*d-1) R := by
  have hy := face s.dimY
  have hl : Face (Line k) 1 := face_plane k 1
  have := (hx.prod hl).sp.2
  have := ((hx.prod hl).prod hx).sp.2
  have := (hy.prod hx).sp.2
  filter_upwards [view_mul H p hx.sp hl.sp, view_line H p,
    view_mul H p (hx.prod hl).sp hx.sp, view_mul H p hy.sp hx.sp,
    highFrob_nat p s.iU, view_excision H p s.union_pb s.union_exc]
    with n xl l amb yx comm ex L R
  obtain ⟨E,sum,lo,_,zero⟩ := ex
  rw [xl,l] at amb
  have eq (i : ℤ) (hi : i ≤ 2*d-1) : pc i R = pc i L + pc i E := by
    obtain ⟨a,b⟩ := FrobeniusProfile.wl (H:=H) ((hx.prod hl).prod hx) s.iU s.cutU i (by omega)
    have u : pc i (view H p _ n) = pc i (view H p s.U n) :=
      spectrum_eq H _ comm ⟨a,b (by omega)⟩
    unfold R L arms
    rw [eq_sub_of_add_eq sum, yx,map_sub,map_add,echo_pc,
      zero (i-1) (arm_inj H s hx h₁ h₂ (by omega)), zero_mul, add_zero,
      map_sub, ← u, amb]
    abel
  constructor
  · intro i hi; rw [eq i hi.le,zero _ (arm_inj H s hx h₁ h₂ (by omega)),add_zero]
  · rw [eq _ le_rfl]; exact le_add_of_nonneg_right (lo _)

end

abbrev nodes := Module.finrank ℂ (H.g s.N 0)

lemma test_blow [Excise H] (hd : 3 ≤ d) :
    ∀ᶠ n in highly, ∃ D,
      Blow (p^n) d (nodes H s) (view H p s.Z n) (view H p s.W n)
        (view H p s.Q n) (view H p (Space k d) n) D := by
  have hn := face s.dimN
  have hw := face s.dimW
  have hq := face s.dimQ
  have := (hn.prod hq).sp.2
  filter_upwards [view_dim_zero H p hn, view_mul H p hn.sp hq.sp,
    view_firm H p hw, view_firm H p hq, space_view H p d (by omega),
    highFrob_nat p s.iQ, view_excision H p s.res_pb s.res_exc]
    with n N M W Q S comm ex
  obtain ⟨D,sum,lo,hi,_⟩ := ex
  refine ⟨D, ?_, ?_, S, ?_, ?_, lo, ?_⟩
  · rw [show (2*d-1 : ℤ) = z d by unfold z; omega]
    exact W.symm
  · rw [show (2*d-2 : ℤ) = ((z d - 1 : ℕ) : ℤ) by unfold z; omega]
    exact Q.symm
  · intro i hi
    obtain ⟨a,b⟩ := FrobeniusProfile.wl (H:=H) (face_space k d) s.iQ s.cutQ i (by omega)
    exact (spectrum_eq H _ comm ⟨a,b (by omega)⟩).symm
  · rw [add_comm, M,N] at sum
    unfold nodes
    rw [eq_sub_of_add_eq sum,mul_sub,mul_one]; abel
  · intro i
    specialize hi i
    rw [M,N,pc_natCast_mul] at hi
    exact hi

variable [IsAlgClosed k] [FixedPointThm.{u}]

lemma variance :
    ∀ᶠ n in highly, ∀ m > 0, ∃ a : ℕ,
      count (p^n) m (lineClass * (view H p s.W n - nodes H s * (view H p s.Q n - 1))
        - (view H p s.Y n)^2) = a := by
  have hn := face s.dimN
  have hq := face s.dimQ
  have hl : Face (Line k) 1 := face_plane k 1
  have := (hn.prod hq).sp.2
  filter_upwards [view_dim_zero H p hn,view_mul H p hn.sp hq.sp,view_line H p,
    view_count H p hn,view_count H p (hn.prod hq),view_count H p (face s.dimW),
    view_count H p (face s.dimY),view_count H p hl,
    highly_all_mul (Counting.excision p s.res_pb s.res_exc),
    highly_all_mul (Counting.cauchy p s.product)]
    with n pts exc line N E W Y L e z m hm
  use fixes p (Line k) (n*m) * fixes p s.Z (n*m) - fixes p s.Y (n*m) ^ 2
  unfold nodes
  rw [← pts, ← line,mul_sub (view H p s.N n), mul_one,← exc]
  rw [map_sub,map_pow,Y m hm,map_mul,L m hm,map_sub,W m hm,map_sub,N m hm,E m hm,
    Nat.cast_sub (z m hm), Nat.cast_mul,Nat.cast_pow]
  have h := congrArg (Nat.cast : ℕ → ℂ) (e m hm)
  simp only [Nat.cast_add] at h
  rw [eq_sub_of_add_eq h,add_comm (fixes p s.N (n*m) : ℂ),sub_sub_eq_add_sub]

theorem test [Excise H] [Geometry]
    [IsProjective X.π] (hx : Face X d) (hd : 3 ≤ d) (hev : Even d) :
    ∀ᶠ n in highly, ∃ m Y, Test (p^n) d m (view H p X n) Y := by
  obtain ⟨_,dim⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hx.dim
  obtain ⟨t,h₁,h₂⟩ := Geometry.setup X d hd hev dim
  have := t.cutQ.closed
  filter_upwards [test_WL H p t hx, test_arms H p t hx h₁ h₂,
    test_blow H p t hd, variance H p t,
    view_count H p (face t.dimQ),view_count H p (face_space k d),
    highly_all_mul (Counting.quad p t.iQ t.equation)]
    with n wl arms blow var Q P cnt
  obtain ⟨_,bl⟩ := blow
  refine ⟨_,_,wl,_,_,_,_,_,arms.1,arms.2,bl,var,fun m hm => ?_⟩
  rw [Q m hm,P m hm,sub_add_eq_add_sub,sub_eq_iff_eq_add,add_comm (_ ^ d)]
  exact_mod_cast (pow_mul p n m ▸ cnt m hm)
