module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Paint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Primitive Hecke characters and their periodic functions. -/

open scoped ComplexConjugate

@[ext]
structure Hecke (K : Type) [Field K] [NumberField K] where
  F : D K
  χ : Tint K
  prim : Primary F χ

variable {K : Type} [Field K] [NumberField K]


lemma Tight.mul_iff {t : Finset (V K)} {I J : D K} {x y : K}
    (hx : Tight t I x) : Tight t (I+J) (x*y) ↔ Tight t J y := by
  refine ⟨fun h v hv ↦ ?_,hx.mul⟩
  have := (h v hv).div (hx v hv)
  rwa [mul_div_cancel_left₀ _ (hx v hv).1,Finsupp.add_apply,add_sub_cancel_left] at this

namespace Hecke

variable (H G : Hecke K)

instance : Zero (Hecke K) := ⟨⟨0,0,Primary.zero⟩⟩
@[simp] lemma F_zero : (0 : Hecke K).F = 0 := rfl
@[simp] lemma χ_zero : (0 : Hecke K).χ = 0 := rfl

lemma nn : 0 ≤ H.F := H.prim.nn
lemma smooth : Smooth H.F.bad H.χ := H.prim.respects.smooth le_rfl

lemma eq_zero (h : ∀ I, Away H.F.bad I → H.χ I = 0) : H = 0 :=
  let ⟨i,j⟩ := H.prim.eq_zero h
  Hecke.ext i j

def combine (d : Disjoint H.F.bad G.F.bad) : Hecke K :=
  ⟨_,_,H.prim.add G.prim d⟩

def echo := Paint.echo H.F.bad H.χ

lemma organic : H.echo ∈ Echo.organic := Paint.organic _ _ H.smooth

lemma bad_some (ne : H.F ≠ 0) : H.F.bad.Nonempty := by
  by_contra h
  exact ne (Finsupp.ext (fun v ↦ D.zero_off H.nn (fun hv ↦ h ⟨v,hv⟩)))

def paint (J : D K) (x : K) :=
  if Tight H.F.bad J x then glow (H.χ (divisor x-J)) else 0

lemma paint_val (J : D K) (x : Kˣ) :
    H.paint J x = Paint.val H.F.bad H.χ (divisor (x : K)-J) := by
  unfold paint Paint.val
  simp only [show Tight H.F.bad J x ↔ Away H.F.bad (divisor (x : K)-J) from
    ⟨Tight.away,Tight.of_away x.ne_zero⟩]

lemma paint_unram (u : H.F = 0) (J : D K) (x : K) :
    H.paint J x = glow (H.χ (-J)) := by
  have hd : H.χ (divisor x) = 0 := by
    by_cases h : x = 0
    · simp [h]
    exact H.prim.respects (Units.mk0 x h) (by rw [u]; exact Near.empty _)
  simp [paint,Tight,u,hd]

lemma paint_origin (r : H.F ≠ 0) (J : D K) : H.paint J 0 = 0 := by
  obtain ⟨v,hv⟩ := H.bad_some r
  exact ite_eq_right (fun t ↦ (t v hv).1 rfl)

lemma paint_zero (J : D K) (x : K) : (0 : Hecke K).paint J x = 1 := by
  simp [(0 : Hecke K).paint_unram rfl]

lemma paint_bound (J : D K) (x : K) : ‖H.paint J x‖ ≤ 1 := by
  unfold paint; split <;> simp

variable {I J : D K} {x y : K}

lemma paint_unit (t : Tight H.F.bad J x) : ‖H.paint J x‖ = 1 := by simp [paint,t]

lemma paint_mul (tx : Tight H.F.bad I x) (J : D K) (y : K) :
    H.paint (I+J) (x*y) = H.paint I x * H.paint J y := by
  by_cases u : H.F = 0
  · simp [H.paint_unram u,glow_add,mul_comm]
  obtain ⟨v,hv⟩ := H.bad_some u
  unfold paint
  rw [ite_eq_left tx]
  simp only [tx.mul_iff]
  split
  next ty =>
    rw [divisor_mul (tx v hv).1 (ty v hv).1, add_sub_add_comm,map_add,glow_add]
  rw [mul_zero]

lemma paint_close (h : ∀ v ∈ H.F.bad, v.Halo (J v + H.F v) (x-y)) :
    H.paint J x = H.paint J y := by
  by_cases u : H.F = 0
  · simp [H.paint_unram u]
  obtain ⟨v,hv⟩ := H.bad_some u
  by_cases t : Tight H.F.bad J y
  · have s := t.close h
    have near := t.near_div h
    have e := H.prim.respects (Units.mk0 (x/y) (div_ne_zero (s v hv).1 (t v hv).1)) near
    rw [Units.val_mk0,divisor_div (s v hv).1 (t v hv).1,map_sub,sub_eq_zero] at e
    simp [paint,s,t,e]
  have s : ¬ Tight H.F.bad J x :=
    fun s ↦ t (s.close (fun v hv ↦ by simpa using (h v hv).neg))
  simp [paint,t,s]

lemma paint_period (h : x-y ∈ D.lat (J+H.F)) : H.paint J x = H.paint J y :=
  H.paint_close (fun v _ ↦ V.lat.mp h v)

lemma paint_shift (J : D K) (a : Away H.F.bad I) (x : K) :
    H.paint (J-I) x = glow (H.χ I) * H.paint J x := by
  have : Tight H.F.bad (-I) 1 :=
    fun v hv ↦ by rw [Finsupp.neg_apply,a v hv,neg_zero]; exact v.one_at
  rw [sub_eq_add_neg,add_comm, ← one_mul x, H.paint_mul this,paint,ite_eq_left this,
    divisor_one,zero_sub,neg_neg,one_mul]

lemma combine_paint (d : Disjoint H.F.bad G.F.bad) (J : D K) (x : K) :
    (H.combine G d).paint J x = H.paint J x * G.paint J x := by
  have : Tight (H.combine G d).F.bad J x ↔ Tight H.F.bad J x ∧ Tight G.F.bad J x := by
    simp only [combine,D.bad_add H.nn G.nn,Tight, Finset.mem_union,
      or_imp,forall_and]
  unfold paint
  simp only [this]
  by_cases t : Tight H.F.bad J x <;> simp [t,combine,glow_add]

def cellSum (J : D K) (f : K → ℂ) : ℂ := ∑ i, f (J.rep H.nn i)

lemma cell_mul {L : D K} (e : L = I + J) (f : K → ℂ)
    (period : ∀ x ∈ L.lat, ∀ y ∈ L.lat, x-y ∈ D.lat (L+H.F) → f x = f y)
    (tx : Tight H.F.bad I x) (hx : x ∈ I.lat) :
    H.cellSum L f = H.cellSum J (fun y ↦ f (x*y)) := by
  subst L
  refine D.sum_rep _ _ f period (fun i ↦ x * J.rep H.nn i) (Fintype.card_fin _)
    (fun i ↦ D.mul_lat hx (J.rep_mem ..)) (fun i j eq ↦ ?_)
  exact J.rep_sep _ (tx.cancel (sub_mem (J.rep_mem _ i) (J.rep_mem _ j))
    (by rw [mul_sub]; exact eq))

lemma cell_congr {f g : K → ℂ} (h : ∀ x ∈ J.lat, f x = g x) :
    H.cellSum J f = H.cellSum J g :=
  Finset.sum_congr rfl (fun i _ ↦ h _ (J.rep_mem _ i))

lemma mul_cell (z : ℂ) (J : D K) (f : K → ℂ) :
    z * H.cellSum J f = H.cellSum J (fun x ↦ z * f x) := Finset.mul_sum ..

lemma cell_const (z : ℂ) (J : D K) :
    H.cellSum J (fun _ ↦ z) = H.F.size * z := by simp [cellSum]

end Hecke
