module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Frond

import OAI.NumberTheory.RankCircuits.XL.Seed.Brooch
import OAI.NumberTheory.RankCircuits.XL.Seed.Glyph
import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open NumberField North Filter Gal

/-! Making the meromorphic frond. -/

namespace Facet

section
variable {G : Type} [Group G] [Fintype G] {π : GQ →* G}

private lemma chant_cert (lc : IsLocallyConstant π)
    (a : G) (dark : ∀ y, y⁻¹ * π conjInf * y ∉ Subgroup.zpowers a)
    (ν : song a) {c : Census}
    (want : ∀ p r, c p r → ν = 0 ∧ mugshot π p r) :
    Certified (sunny π) c (fun g ↦ Chant a ν (π g)) := by
  let H := Subgroup.zpowers a
  let batch (s : Finset G) : Scoreline := fun g ↦
    (∑ y ∈ s, ν.pulse glow (y⁻¹ * π g * y)) / orderOf a
  have each (x) : Certified (sunny π) c (batch (block π H x)) := by
    obtain ⟨K,f,n,a₀,h⟩ := room π lc H x
    have := h.night dark
    obtain ⟨χ,e⟩ := h.hum lc ν
    have fml : batch (block π H x) = χ.glyph := by
      funext g
      dsimp only [batch]
      rw [h.sum ν _ e,Nat.card_zpowers,nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (orderOf_pos a).ne')]
      rfl
    rw [fml]
    apply χ.certified
    · intro g pg b
      obtain ⟨t,rfl⟩ := a₀.trans b
      rw [χ.hush_smul]
      have u : x⁻¹ * π (t⁻¹*g*t)*x = 1 := by simp [pg]
      have m := (h (t⁻¹*g*t)).mpr (by rw [u]; exact one_mem _)
      exact ⟨m,by rw [e _ m,u,ν.one]⟩
    · intro p r h
      refine ⟨fun b g m ↦ ?_,(want p r h).2⟩
      obtain ⟨t,n,eq⟩ := χ.across a₀ b m
      rw [← eq,e _ n,(want p r h).1]; rfl
  let B := block π H
  have mem (x y) : y ∈ B x ↔ Junior π H x y := by simp [B,block]
  have cell (x) : (Finset.univ.filter fun y ↦ B y = B x) = B x := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun eq ↦ by rw [← eq,mem]; exact Junior.refl, fun m ↦ ?_⟩
    ext z
    rw [mem,mem]
    have r := (mem _ _).mp m
    exact ⟨r.trans,r.symm.trans⟩
  let part (s) := batch (Finset.univ.filter fun y ↦ B y = s)
  have eq : (fun g ↦ Chant a ν (π g)) = ∑ s ∈ Finset.univ.image B, part s := by
    funext g
    rw [Finset.sum_apply]
    unfold part batch Chant
    rw [← Finset.sum_div,Finset.sum_fiberwise_of_maps_to (fun _ m ↦ Finset.mem_image_of_mem _ m)]
  rw [eq]
  let C : AddSubmonoid Scoreline :=
    { carrier := {h | Certified (sunny π) c h}
      zero_mem' := Certified.zero
      add_mem' := Certified.add }
  apply C.sum_mem
  rintro s m
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp m
  unfold part; rw [cell]
  exact each x

end

variable (r : GRes trio)

private def face : GQ →* G := r.rho.toHomUnits

private lemma face_one (g) : face r g = 1 ↔ r.rho g = 1 :=
  ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩

private lemma face_det (g) : (face r g).val.det = cycl₁ trio g :=
  r.det g

private lemma lc : IsLocallyConstant (face r) := by
  have f := (IsLocallyConstant.iff_continuous _).mpr r.continuous
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  exact ((IsLocallyConstant.iff_eventually_eq _).mp f g).mono (fun _ h ↦ Units.ext h)

private lemma frost_dark {a} (h : Frost a) (y) :
    y⁻¹ * face r conjInf * y ∉ Subgroup.zpowers a := by
  intro m
  have sq : (y⁻¹ * face r conjInf * y)^2 = 1 := by
    have c : (face r conjInf)^2 = 1 := by rw [← map_pow,conjInf_sq,map_one]
    calc
      _ = y⁻¹ * (face r conjInf)^2 * y := by rw [pow_two,pow_two]; group
      _ = 1 := by rw [c,mul_one,inv_mul_cancel]
  have det : (y⁻¹ * face r conjInf * y).val.det = -1 := by
    simpa only [Units.val_mul, inv_inv,face_det,cycl₁_conjInf]
      using! Matrix.det_units_conj y⁻¹ (face r conjInf).val
  obtain ⟨i,hi,e⟩ := shortPow a m
  rw [← e] at sq det
  rw [h _ hi sq] at det
  exact (by decide : (1:k) ≠ -1) det

private def R := silk.comp (face r)
private def songline : Scoreline := fun g ↦ θ (face r g)

private lemma tuned : ∃ C, Tuned (clearDay r) (songline r) C := by
  let c : Census := fun _ _ ↦ False
  have ok (a) (h : Frost a) (ν : song a) :=
    chant_cert (c := c) (lc r) a (frost_dark r h) ν (fun _ _ ↦ False.elim)
  obtain ⟨ν,μ,e⟩ := chant_main
  obtain ⟨C,f,_⟩ := (ok _ frost_v ν).sub (ok _ frost_t μ)
  rw [show sunny (face r) = clearDay r by funext; exact propext (face_one ..)] at f
  exact ⟨C,by rw [show songline r = _ from ?_]; exact f; exact funext (fun _ ↦ (e _).symm)⟩

private lemma bill :
    Certified (sunny (face r)) (mugshot (face r)) (quartet (songline r)) := by
  have ok (a) (h : Frost a) :=
    chant_cert (c := mugshot (face r)) (lc r) a (frost_dark r h) 0 (fun _ _ m ↦ ⟨rfl,m⟩)
  have s := (ok _ frost_u).sub (ok _ frost_v)
  rw [show quartet (songline r) = _ from ?_]
  · exact ((ok _ frost_one).sub (ok _ frost_z)).sub (s.add s)
  · funext g
    unfold quartet songline
    rw [← chant_pair, two_mul]; rfl

private lemma tame_cost {C} (f : Tuned (clearDay r) (songline r) C)
    (p : Nat.Primes) (t : r.Tame p) :
    padicValRat p C ≤ 2 := by
  have ev := (continuous_loc p).continuousAt (x := 1) |>.eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp (lc r) (loc p 1))
  obtain ⟨n,h,e⟩ := (gentle_tau p).hit ev
  have a : 0 < n := Nat.pos_of_ne_zero (fun hn ↦ h (hn.symm ▸ dvd_zero _))
  change face r (loc p ((tau p)^n)) = face r (loc p 1) at e
  rw [map_pow,map_pow,map_one,map_one] at e
  have k : mugshot (face r) p (charge p n) :=
    ⟨fun g m ↦ (face_one ..).mpr (t g m), n,a,h,e,rfl⟩
  have le : (padicValRat p C : ℝ) ≤ 2 := by
    rw [← f.billed p (bill r) k]
    exact charge_trace p a (R r) (by rw [R,MonoidHom.comp_apply,← map_pow,e,map_one])
  exact_mod_cast le

private lemma ur_cost {C} (f : Tuned (clearDay r) (songline r) C)
    (p : Nat.Primes) (u : r.Ur p) :
    padicValRat p C = 0 := by
  have k : mugshot (face r) p (charge p 1) :=
    ⟨fun g m ↦ (face_one ..).mpr (u g (wild_le_inertia p m)),
      1,one_pos,fun h ↦ p.prop.ne_one (Nat.eq_one_of_dvd_one h),by
        rw [pow_one,face_one]; exact u _ (tau_mem p), rfl⟩
  simpa [charge_one] using (f.billed p (bill r) k).symm

theorem fern (ad : r.Adequate) : Nonempty (Frond r) := by
  obtain ⟨C,f⟩ := tuned r
  have cost := fun p ↦ And.intro (fun h ↦ (ur_cost r f p h).le) (tame_cost r f p)
  obtain ⟨E,n,ε,o,h,a,m,t⟩ := f
  have z : 2 = (2 : ℂ)*n := by rw [← a,songline,map_one,θ_one]
  obtain rfl : n = 1 := Int.cast_injective (α := ℂ) (by rw [Int.cast_one]; linear_combination -z/2)
  refine ⟨⟨satin.comp (face r), ?_, ?_, fun g ↦ satin_red (face r g),R r,
    ⟨ad,?_,?_,fun g ↦ silk_unitary (face r g)⟩,fun g ↦ satin_agrees (face r g),
    E,o,h,C,ε,m,t,fun p _ ↦ cost p⟩⟩
  · intro; rw [MonoidHom.comp_apply,satin_det,face_det]
  · intro; rw [MonoidHom.comp_apply,← map_one satin,satin_inj.eq_iff,face_one]
  · intro; rw [R,MonoidHom.comp_apply,← map_one silk,silk_inj.eq_iff,face_one]
  · intro; rw [R,MonoidHom.comp_apply,silk_det,face_det]
