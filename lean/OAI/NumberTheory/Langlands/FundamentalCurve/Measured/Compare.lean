module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Price

import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Valuative
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits.Interpolation

/-!
# The tile comparison

If after passing to local-rational functions on a tile, one bundle is tropically
bounded by another up to a principal, its sample price there is bounded by the
other price. This enables positive extension.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open Trop CategoryTheory
open Trop.System

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {G : Type}

lemma prod_bundle (u : ℕ → (↑R)ˣ) (s : Finset ℕ) :
    (∏ i ∈ s, pencil k (u i : R)).Bundle := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one
  | insert _ _ h ih => rw [Finset.prod_insert h]; exact .mul (.unit _) ih

lemma bundle_contains (h : ManyUnits k R) {ι : Type} [Finite ι] (v : ι → R) :
    ∃ Z : Trop.System k R, Z.Bundle ∧ ∀ i, v i ∈ Z.sub := by
  let X := Trop.System.span k (insert 1 (Set.range v)) ((Set.finite_range _).insert _)
    ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert ..)))
  obtain ⟨d,u,_,he⟩ := h.interpolation X (X.one_le.mpr (Submodule.subset_span (Set.mem_insert ..)))
  specialize he 1 (Finset.range (1+d)) (by simp)
  rw [pow_one] at he
  exact ⟨_,prod_bundle u (Finset.range (1+d)),fun i =>
    he (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))⟩

namespace Atlas
variable {P : Patch R} (A : Atlas R P) {s t : P.Tile}

/-- Any system can locally be cleared into a bundle. -/
public lemma buffer (h : ManyUnits k R) (C : System k (A.F s))
    (x) (hx : x ∈ s) : ∃ u : P.Tile, x ∈ u ∧ ∀ t (g : t ≤ s), t ≤ u →
      ∃ (v : (↑(A.F t))ˣ) (Z : System k R), Z.Bundle ∧
        single k v * C.map (A.res g).hom ≤ Z.map (A.inc t).hom := by
  obtain ⟨z,hz⟩ := C.fg
  obtain ⟨u,f,xu,b,hb,hc⟩ := A.clear z x hx
  choose c he using fun a : z => hc a a.prop
  obtain ⟨Z,hz',hz''⟩ := bundle_contains h c
  refine ⟨u,xu,fun t g p =>
    ⟨((A.inc_unit b).mpr (p.trans hb)).unit,Z,hz',?_⟩⟩
  rw [le_def,System.sub_mul,sub_single,sub_map,← hz,Submodule.map_span,
    Submodule.span_mul_span,Submodule.span_le]
  rintro _ ⟨_,rfl : _ = _, _,⟨a,ha,rfl⟩,rfl⟩
  refine ⟨_,hz'' ⟨a,ha⟩,?_⟩
  change A.inc t _ = A.inc t b * A.res g _
  rw [← A.res_inc p, ← he, map_mul,A.res_inc,A.res_res]

lemma finite_rel {X Y : System k R} (b : R)
    (h : ∀ x ∈ X.sub, A.inc s (b*x) ∈ (Y.map (A.inc s).hom).sub) :
    ∃ E : Finset R, (∀ e ∈ E, s ≤ (P.D e)ᶜ) ∧ ∀ I : Ideal R, (∀ e ∈ E, e ∈ I) →
      ∀ x ∈ X.sub, ∃ y ∈ Y.sub, b*x - y ∈ I := by
  obtain ⟨n,z,hz⟩ := X.exists_fin
  choose y hy he using (show ∀ i, ∃ y ∈ Y.sub, A.inc s y = A.inc s (b * z i) from
    fun i => h _ (hz ▸ Submodule.subset_span (Set.mem_range_self i)))
  let f i := b * z i - y i
  refine ⟨(Set.finite_range f).toFinset, ?_, ?_⟩
  · simp [← A.inc_zero, f, he]
  · intro I hi x hx
    rw [← hz] at hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨_,hy i,hi (f i) (by simp)⟩
    | zero => exact ⟨0,Y.sub.zero_mem,by simp⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨v,hv,h⟩ := ih
      obtain ⟨w,hw,h'⟩ := jh
      refine ⟨_, Y.sub.add_mem hv hw, ?_⟩
      rw [mul_add, add_sub_add_comm]
      exact I.add_mem h h'
    | smul a _ _ ih =>
      obtain ⟨v,hv,h⟩ := ih
      exact ⟨_,Y.sub.smul_mem a hv,by rw [mul_smul_comm,← smul_sub]; exact (I.restrictScalars k).smul_mem a h⟩

end Atlas

namespace Lab

open Grove

variable (L : Lab R G) (m : L.Sample) (A : Atlas R m.P)
  {s : m.P.Tile} {X Y : System k R}

lemma literal (hx : X.Bundle) (hy : Y.Bundle)
    {v : (↑(A.F s))ˣ}
    (h : single k v * X.map (A.inc s).hom ≤ Y.map (A.inc s).hom) :
    L.price m s X.term ≤ L.price m s Y.term := by
  have hi (x) (hm : x ∈ X.sub) : ↑v * A.inc s x ∈ (Y.map (A.inc s).hom).sub :=
    h (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton _)) ⟨_,hm,rfl⟩)
  have hi1 := hi _ hx.one_mem
  rw [map_one,mul_one] at hi1
  obtain ⟨b,-,hb⟩ := hi1
  change A.inc s b = ↑v at hb
  obtain ⟨E,he,hi'⟩ := A.finite_rel (s := s) (X := X) (Y := Y) b
    (fun x xX => by rw [map_mul,hb]; exact hi x xX)
  apply m.compare (L.cost X) (L.valid _) _ b E
    ((A.inc_unit _).mp (hb.symm ▸ v.isUnit)) he
  intro g _ r hE ε he
  obtain ⟨n, hn⟩ := (L.heat.compare g b hx hy (hi' _ hE) ε he).exists
  let p := (L.S.supp b).indicator (L.pay X.term)
  obtain ⟨w,hw⟩ : ∃ w : L.S.Wallet (L.S.ker g (b^n)), L.S.size g (b^n) < 1 → w.eval p ≤ 0 := by
    by_cases hk : L.S.size g (b^n) < 1
    · obtain ⟨w,hw⟩ := clear_nil (p := p)
        (fun _ hh => Set.indicator_of_notMem (not_not.mpr hh) _) _ n (L.S.ker_mem hk)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨L.S.here _,fun hh => (hk hh).elim⟩
  refine ⟨L.S.fork g (b^n) w (L.S.here _), ?_⟩
  rw [fork_eval,here_eval]
  let i := L.S.quot g (b^n)
  refine le_trans (b := L.S.mix _ _ 0 (L.pay X.term i)) (L.S.mix_mono _ _ hw ?_) ?_
  · intro hq
    by_cases hi : i ∈ L.S.supp b
    · exact (Set.indicator_of_mem hi _).le
    · exact (Set.indicator_of_notMem hi _).le.trans ((L.cost X).nonneg (r.trans (.quot hq)))
  · rw [mix,mul_zero,zero_add]
    exact hn

lemma iterate {M : Type} [CommMonoid M] [PartialOrder M] [IsOrderedMonoid M]
    {X Y C : M} (h : X * C ≤ Y * C) (hc : 1 ≤ C) (n : ℕ) :
    X ^ n ≤ Y ^ n * C := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc]
    calc
      _ ≤ X * (Y ^ n * C) := by gcongr
      _ = Y ^ n * (X * C) := mul_left_comm ..
      _ ≤ _ := by gcongr

lemma map_single {R T : CommAlgCat.{0} k} (f : R →ₐ[k] T) (v : (↑R)ˣ) :
    (single k v).map f = single k (Units.map f.toMonoidHom v) := by
  apply sub_injective
  rw [sub_map,sub_single,sub_single,Submodule.map_span,Set.image_singleton]
  rfl

lemma map_res {t} (f : t ≤ s) (X : System k R) :
    (X.map (A.inc s).hom).map (A.res f).hom = X.map (A.inc t).hom := by
  rw [← System.map_comp, ← A.natural f]
  rfl

lemma buffered (hx : X.Bundle) (hy : Y.Bundle) {C : System k (A.F s)}
    (h : ∀ n : ℕ, ∃ v : (↑(A.F s))ˣ, single k v * (X^n).map (A.inc s).hom ≤
      (Y^n).map (A.inc s).hom * C) (w : (↑(A.F s))ˣ) {Z : System k R} (hz : Z.Bundle)
    (hc : single k w * C ≤ Z.map (A.inc s).hom) :
    L.price m s X.term ≤ L.price m s Y.term := by
  by_contra! hh
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hh) (L.price m s Z.term)
  obtain ⟨v,hv⟩ := h n
  rw [smul_sub,← map_nsmul,← map_nsmul,← term_pow,← term_pow,
    lt_sub_iff_add_lt',← map_add,← term_mul] at hn
  apply hn.not_ge
  apply L.literal m A (hx.pow n) ((hy.pow n).mul hz) (v := w*v)
  rw [single_mul,mul_assoc,System.map_mul]
  apply le_trans (mul_le_mul' le_rfl hv)
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl hc

public lemma price_compare (hx : X.Bundle) (hy : Y.Bundle)
    {v : (↑(A.F s))ˣ}
    (h : prin k v + A.sendT s X.term ≤ A.sendT s Y.term) :
    L.price m s X.term ≤ L.price m s Y.term := by
  unfold Atlas.sendT at h
  rw [← term_map,← term_map, ← term_single, ← term_mul, term_le_iff_reduction] at h
  obtain ⟨n,hn⟩ := h
  let C := (single k v * X.map (A.inc s).hom ⊔ Y.map (A.inc s).hom)^n
  have hc : 1 ≤ C := one_le_pow_of_one_le' (le_trans (by
    simpa using System.map_mono (A.inc s).hom hy.one_le) le_sup_right) _
  apply tile_induction (s := s) (fun t _ => L.price m t X.term ≤ L.price m t Y.term)
  · simp
  · intro _ _ _ _ d hl hr
    rw [L.price_split m d, L.price_split m d (D := Y.term)]
    exact add_le_add hl hr
  intro x hx'
  obtain ⟨u,xu,hu⟩ := A.buffer L.many C x hx'
  refine ⟨u,xu,fun t g p => ?_⟩
  obtain ⟨w,Z,hz,hz'⟩ := hu t g p
  refine L.buffered m A hx hy (fun i => ?_) w hz hz'
  have hi := System.map_mono (A.res g).hom (iterate hn hc i)
  rw [mul_pow,← System.map_pow,← System.map_pow, ← single_pow,
    System.map_mul, System.map_mul, map_single, map_res, map_res] at hi
  exact ⟨_,hi⟩

end Lab
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
