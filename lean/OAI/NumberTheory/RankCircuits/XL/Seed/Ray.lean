module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Near
public import OAI.NumberTheory.RankCircuits.XL.Seed.DNorm

import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Finite ray groups and smooth quotients. -/

variable {K : Type} [Field K] [NumberField K]


def divAdd : Additive Kˣ →+ D K where
  toFun x := divisor x.toMul.val
  map_zero' := divisor_one
  map_add' x y := divisor_mul x.toMul.ne_zero y.toMul.ne_zero

lemma divAdd_apply (x : Kˣ) : divAdd (.ofMul x) = divisor (x : K) := rfl

namespace D

def principal (F : D K) : AddSubgroup (awayGroup F.bad) where
  carrier := {J | ∃ x : Kˣ, Near F x ∧ divisor (x : K) = J.val}
  zero_mem' := ⟨1,Near.one _,divisor_one⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,e⟩ ⟨y,hy,e'⟩
    exact ⟨x*y,hx.mul hy,(divisor_mul x.ne_zero y.ne_zero).trans (congrArg₂ _ e e')⟩
  neg_mem' := by
    rintro _ ⟨x,hx,e⟩
    exact ⟨x⁻¹,by simpa using hx.inv,by simp [divisor_inv,e]⟩

abbrev Ray (F : D K) := awayGroup F.bad ⧸ F.principal

def ray (F : D K) : D K →+ F.Ray :=
  (QuotientAddGroup.mk' _).comp (toAway F.bad)

lemma ray_mk {F : D K} (J : awayGroup F.bad) : F.ray J.val = (J : F.Ray) :=
  congrArg _ (Subtype.ext (Away.cut_eq J.property) : toAway _ J.val = J)

lemma ray_zero {F I : D K} (h : Away F.bad I) :
    F.ray I = 0 ↔ ∃ x : Kˣ, Near F x ∧ divisor (x : K) = I := by
  rw [show I = (⟨I,h⟩ : awayGroup F.bad).val from rfl, ray_mk]
  exact QuotientAddGroup.eq_zero_iff ..

lemma ray_surj (F : D K) (c : F.Ray) :
    ∃ I, Away F.bad I ∧ F.ray I = c :=
  ⟨_, c.out.property, (ray_mk c.out).trans (Quotient.out_eq _)⟩

lemma class_representatives (K : Type) [Field K] [NumberField K] :
    ∃ s : Set (D K), s.Finite ∧ ∀ J, ∃ I ∈ s, ∃ x : Kˣ, divisor (x : K) = J-I := by
  let Cl := FI K ⧸ (toPrincipalIdeal (𝓞 K) K).range
  have : Finite Cl := Finite.of_equiv _ (ClassGroup.equiv K).toEquiv
  refine ⟨Set.range (fun c : Cl ↦ FI.fac c.out), Set.finite_range _, fun J ↦ ?_⟩
  let c : Cl := J.fi
  obtain ⟨x,h⟩ := QuotientGroup.eq_iff_div_mem.mp
    ((Quotient.out_eq c).symm : (J.fi : Cl) = _)
  refine ⟨_, ⟨c,rfl⟩, x, ?_⟩
  rw [toPrincipalIdeal_eq_iff] at h
  have : FI.principal x = J.fi / c.out := Units.ext h
  simpa [← fi_divisor, div_eq_mul_inv, FI.fac_mul, FI.fac_inv, sub_eq_add_neg]
    using congrArg FI.fac this

lemma ray_effective (F : D K) (c : F.Ray) :
    ∃ I, Away F.bad I ∧ F.ray I = c ∧ 0 ≤ I := by
  obtain ⟨J,h,rfl⟩ := F.ray_surj c
  obtain ⟨x,hx,h',hle⟩ := h.move F.bad
  exact ⟨_,h',by rw [map_add,(ray_zero hx.away).mpr ⟨_,hx,rfl⟩,add_zero],hle⟩

lemma ray_finite {F : D K} (hf : 0 ≤ F) : Finite F.Ray := by
  obtain ⟨s,fin,h⟩ := class_representatives K
  have := fin.to_subtype
  let prop (c : F.Ray) (p : s × Fin F.size) :=
    ∃ x : Kˣ, Tight F.bad (-p.1.val) x ∧
      F.ray (divisor (x : K) + p.1.val) = c ∧
      (x : K) - rep (-p.1.val) hf p.2 ∈ lat (-p.1.val + F)
  have choice : ∀ c, ∃ p, prop c p := by
    intro c
    obtain ⟨J,hJ,e,le⟩ := F.ray_effective c
    obtain ⟨I,hI,x,hx⟩ := h J
    have eq : divisor (x : K) - -I = J := by rw [hx]; abel
    obtain ⟨i,hi⟩ := rep_cover (-I) hf
      ((lat_iff x.ne_zero).mpr (sub_nonneg.mp (eq.symm ▸ le)))
    subst J
    exact ⟨(⟨I,hI⟩,i),x,Tight.of_away x.ne_zero hJ,by simpa using e,hi⟩
  choose p hp using choice
  apply Finite.of_injective p
  intro c d eq
  have := hp c
  rw [eq] at this
  obtain ⟨x,_,ex,hx⟩ := this
  obtain ⟨y,ty,ey,hy⟩ := hp d
  have near : Near F ((x / y : Kˣ) : K) := by
    have := sub_mem hx hy
    rw [sub_sub_sub_cancel_right] at this
    rw [Units.val_div_eq_div_val]
    exact ty.near_div (fun v _ ↦ V.lat.mp this v)
  rw [← ey,← ex, ← sub_eq_zero, ← map_sub, add_sub_add_right_eq_sub,
    ← divisor_div x.ne_zero y.ne_zero, ← Units.val_div_eq_div_val]
  exact (ray_zero near.away).mpr ⟨_,near,rfl⟩

end D

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {q : D K →+ A} {t u : Finset (V K)} {F G I J : D K}

def Respects (F : D K) (q : D K →+ A) : Prop :=
  ∀ (x : Kˣ), Near F x → q (divisor (x : K)) = 0

def Smooth (t : Finset (V K)) (q : D K →+ A) : Prop :=
  ∃ n, Respects (deep t n) q

lemma Respects.mono (h : Respects F q) (le : F ≤ G) : Respects G q :=
  fun x hx ↦ h x (hx.mono le)

lemma Respects.smooth (h : Respects F q) (s : F.bad ⊆ t) : Smooth t q :=
  let ⟨_,le⟩ := le_deep s
  ⟨_,h.mono le⟩

lemma Respects.post (h : Respects F q) (f : A →+ B) : Respects F (f.comp q) :=
  fun x hx ↦ by rw [AddMonoidHom.comp_apply,h x hx,map_zero]

lemma Respects.eq (h : Respects F q) (hi : Away F.bad I) (hj : Away F.bad J)
    (e : F.ray I = F.ray J) : q I = q J := by
  obtain ⟨x,hx,h'⟩ := (D.ray_zero (hi.sub hj)).mp (by rw [map_sub,e,sub_self])
  rw [← sub_eq_zero, ← map_sub, ← h']
  exact h x hx

lemma D.ray_respects (F : D K) : Respects F F.ray :=
  fun _ hx ↦ (ray_zero hx.away).mpr ⟨_,hx,rfl⟩

lemma Smooth.post (h : Smooth t q) (f : A →+ B) : Smooth t (f.comp q) :=
  let ⟨_,hr⟩ := h
  ⟨_,hr.post f⟩

lemma Smooth.mono (h : Smooth t q) (s : t ⊆ u) : Smooth u q :=
  let ⟨_,hr⟩ := h
  hr.smooth (by simpa)

lemma Smooth.congr {q' : D K →+ A} (h : Smooth t q)
    (e : ∀ I, Away t I → q I = q' I) : Smooth t q' :=
  let ⟨n,hr⟩ := h
  ⟨n,fun x hx ↦ by rw [← e _ (by simpa using hx.away)]; exact hr x hx⟩

lemma Smooth.move (h : Smooth t q) (hi : Away t I) (u : Finset (V K)) :
    ∃ J, Away u J ∧ q J = q I := by
  obtain ⟨n,hr⟩ := h
  obtain ⟨x,hx,h',-⟩ := Away.move (F := deep t n) (J := I) (by simpa) u
  exact ⟨_,h', by rw [map_add, hr x hx, add_zero]⟩

lemma Smooth.finite_image (h : Smooth t q) : (q '' {I | Away t I}).Finite := by
  obtain ⟨n,hr⟩ := h
  let F := deep t n
  choose r a e using F.ray_surj
  have : Finite F.Ray := D.ray_finite (deep_nn _ _)
  refine (Set.finite_range (fun c ↦ q (r c))).subset ?_
  rintro _ ⟨I,(hi : Away _ _),rfl⟩
  exact ⟨F.ray I,hr.eq (a _) (by simpa) (e _)⟩

structure IsSmoothQuot (t : Finset (V K)) (q : D K →+ A) : Prop where
  smooth : Smooth t q
  onto : ∀ a, ∃ I, Away t I ∧ q I = a

lemma D.ray_quot (F : D K) : IsSmoothQuot F.bad F.ray :=
  ⟨F.ray_respects.smooth le_rfl,F.ray_surj⟩

lemma IsSmoothQuot.finite (h : IsSmoothQuot t q) : Finite A :=
  Set.finite_univ_iff.mp (h.smooth.finite_image.subset (fun a _ ↦ h.onto a))

lemma IsSmoothQuot.mono (h : IsSmoothQuot t q) (s : t ⊆ u) : IsSmoothQuot u q where
  smooth := h.smooth.mono s
  onto a := by
    obtain ⟨I,hi,rfl⟩ := h.onto a
    exact h.smooth.move hi u

def awayImage (t : Finset (V K)) (q : D K →+ A) : AddSubgroup A := (awayGroup t).map q

def toImage (t : Finset (V K)) (q : D K →+ A) : D K →+ awayImage t q :=
  (q.comp (cut t)).codRestrict _ (fun I ↦ ⟨_,away_cut t I,rfl⟩)

omit [NumberField K] in
lemma Away.toImage_val (h : Away t I) (q : D K →+ A) : (toImage t q I).val = q I :=
  congrArg q h.cut_eq

lemma Smooth.toImage_quot (h : Smooth t q) : IsSmoothQuot t (toImage t q) where
  smooth :=
    let ⟨n,hr⟩ := h
    ⟨n,fun x hx ↦ Subtype.ext ((Away.toImage_val (by simpa using hx.away) q).trans (hr x hx))⟩
  onto a :=
    let ⟨_,hi,e⟩ := a.prop
    ⟨_,hi,Subtype.ext ((Away.toImage_val hi q).trans e)⟩
