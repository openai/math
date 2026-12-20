/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Chime
public import OAI.NumberTheory.RankCircuits.Crystal.Tiltway
public import OAI.NumberTheory.RankCircuits.Crystal.Exploit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Harp Crystal Deck Port

variable {s : Slot} (l : Low s)

/- Frobenius cost asymptotic at stops. -/
include l in
lemma stop_flashes {p} (hp : z.Stop s p) : Flashes (gust z.E p) s.a := by
  have h := (HitSide.lo.eligible_iff ..).mp (z.main.hits_eligible hp)
  change hiSlot.a ≤ p.num * s.a ∧ p.num * s.b ≤ hiSlot.b at h
  have d : p.num * s.a ≤ hiSlot.b :=
    (mul_le_mul_of_nonneg_left s.lt.le (by trop)).trans h.2
  unfold Flashes
  rw [gust_q]
  refine ⟨by trop,by trop only [l,z.pool_hits_num l hp],?_⟩
  rw [← hiSlot_eq.1]
  have lo := h.1
  generalize p.num * s.a = x at *
  change x / hiSlot.a =ₐ[chink] 1
  xtrop +cash only [lo,d,hiSlot.rel_width]

@[trop_unfold] def headwind (s : Slot) := hsqrt (anchorFreq / s.a)
include l in
lemma hub_headwind : Hub (headwind s) := by trop

lemma conjugate_pm {k : NF} {I : NSA.Obj.{0}} [h : HFinite I]
    {A B : k.mat I I} {f : HPerm I}
    (w : ∀ x y, A x y = B (f x) (f y)) : A = (k.pm f)⁻¹ * B * k.pm f := by
  rw [← NF.pm_flip]
  standardize with h w
  classical
  let := Fintype.ofFinite I
  ext x y
  simp [Matrix.mul_apply,w,Equiv.eq_symm_apply]

lemma grow_zero {E : EC.Env} (i : Iris E) (x) : Igneous.grow i 0 x = 0 := by
  standardize; simp [Forecast.grow]

lemma gust_bulks (E : EC.Env) (p) :
    bulk (star (gen (gust E p))) = p.nat ∧
    bulk (0 : Ore (gust E p)) = 0 := by
  standardize; rw [Burst.size_star, Burst.size_gen]
  exact ⟨rfl,by simp [Burst.size]⟩

lemma headwind_sq : (headwind s)^2 = anchorFreq / s.a := by
    have : 0 ≤ anchorFreq / s.a := by trop
    unfold headwind; standardize with this; exact Real.sq_sqrt this

include l in
lemma stop_wind {p} (hp : z.Stop s p) :
    Wind (headwind s) (headwind s) p.nat 0 := by
  have f := z.stop_flashes l hp
  unfold Flashes at f
  rw [gust_q] at f
  unfold Wind
  rw [hnatCast_zero]
  change p.num / headwind s ^ 2 =ₐ[gS.v] 1 ∧ _
  rw [headwind_sq,div_div_eq_mul_div]
  trop

variable [PlaceAPI]
include l

lemma chase_breezy (a : Duet) (v : Cols) :
    let m := oneRow z.E (duetRow a 0) v
    z.Breezy (tileColor z.E) m m m (headwind s) (headwind s) (z.fChase s a) := by
  dsimp only
  refine ⟨_,(z.sticker_fChase l a).badge,fun p hp => ⟨_,_,z.stop_wind l hp,?_⟩⟩
  rintro i rfl
  have test := z.pool_test l hp
  obtain ⟨ea,eb⟩ := gust_bulks z.E i.p
  refine ⟨_,_,opack (fun x => bud i (oneRow z.E (duetRow a 0) v x)),ea,eb,fun g => ?_,
    fun _ => ⟨0,fun x _ => ?_⟩⟩
  · apply conjugate_pm
    intro x y
    standardize with test
    exact Wire.chase_pull a i test v g x y
  · rw [grow_zero,grow_star_gen]
    standardize; rw [add_zero,add_zero]

end OAI.NumberTheory.RankCircuits.Archive
