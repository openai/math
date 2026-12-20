module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Segre
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-!
# Mixed positivity and the cycle theorem
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

open Scheme.IdealSheafData

variable [IsAlgClosed k]

/-- Proper-to-affine rigidity, as for instance in MixedTate.AV.CodeRigidity. -/
lemma factor_affine (p : PC X d) {Y : Scheme} [IsAffine Y] (f : X.X ⟶ Y) :
    ∃ g : Sp k ⟶ Y, f = X.π ≫ g := by
  obtain ⟨s⟩ := p.sect
  refine ⟨s.hom ≫ f, ext_of_isAffine ?_⟩
  let u := s.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom
  have : Mono u := by
    have := p.integral
    have := p.sp.proper
    let := (isField_of_universallyClosed k X.π).toField
    exact ConcreteCategory.mono_of_injective u u.hom.injective
  apply (cancel_mono u).mp
  unfold u
  rw [← Scheme.Hom.comp_appTop_assoc, ← Scheme.Hom.comp_appTop_assoc]
  have e : s.hom ≫ X.π = 𝟙 (Sp k) := s.over
  rw [← Category.assoc s.hom X.π, e, Category.id_comp]

lemma exists_cutting_coord (p : PC X d)
    {ι : Type} (f : X.X ⟶ PSpace ι)
    (nf : ¬∃ g : Sp k ⟶ PSpace ι, f = X.π ≫ g) (x : X.X) :
    ∃ s, (f.lineMap (PSpace.O1 ι)).Reg s ∧ IsUnit (s x) ∧ ∃ y, ¬IsUnit (s y) := by
  have ha := PSpace.generates_pull_X f
  obtain ⟨i,hi⟩ := ha.exists_isUnit x
  refine ⟨_,ha.reg i,hi,?_⟩
  by_contra! h
  let U := PSpace.chart i
  have : IsAffine (U : Scheme) := PSpace.isAffineOpen_chart i
  have hu : Set.range f ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,((PSpace.hasCoords_pull_X f).mem_chart i y).mpr (h y)⟩,rfl⟩
  obtain ⟨g,hg⟩ := factor_affine p (IsOpenImmersion.lift _ _ hu)
  exact nf ⟨g ≫ U.ι, by rw [← Category.assoc, ← hg, IsOpenImmersion.lift_fac]⟩

omit [IsAlgClosed k] in
lemma cutting_ideal (p : PC X d)
    {x : X.X} (g : GenPt x) {L : X.X.Line} {s} (hs : L.Reg s)
    (hn : IsUnit (s x)) (hz : ∃ y, ¬IsUnit (s y)) :
    ∃ I : X.X.IdealSheafData,
      (∀ y, I.stalk y = Ideal.span {s y}) ∧ I.IsCartier ∧ ∃ y : X.X, y ∈ I.support := by
  obtain ⟨I,h⟩ := exists_ideal_line hs
  obtain ⟨y,hy⟩ := hz
  refine ⟨I,h,isCartier_line hs ?_ h,y,?_⟩
  · have := p.integral
    intro z
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro e
    have hb := Sheets.RegAt.eventuallyEq (hs z) (L.regAt_zero z) e
    have := (show IsUnit (show X.X.Os x from s x) from hn)
    exact this.ne_zero (hb.filter_mono (g.specializes (Set.mem_univ z))).self_of_nhds
  · rwa [mem_support_iff_stalk_ne_top, h, Ne, Ideal.span_singleton_eq_top]

namespace Tracing

variable [CycleIntersection] [ChernIdentities.{u}] [Cutting] [CharZero E]
variable (r : H.Tracing c t)
include r

lemma effective_degree (p : PC X d) {i} (z : X.Cycles i)
    (nonneg : ∀ x, 0 ≤ z.coeff x) (pos : ∃ x, 0 < z.coeff x)
    (L : X.X.Line) (hL : L.IsVeryAmple X.π) :
    ∃ n : ℕ, 0 < n ∧
      t X (H.totalCycle c X i z * H.cTotal c X L ^ (d-i)) = (n : E) := by
  let m (x) := (z.coeff x).toNat
  have coeff (x) : z.coeff x = m x := (Int.toNat_of_nonneg (nonneg x)).symm
  choose n hn e using fun x => r.degree p.sp x hL
  refine ⟨∑ x ∈ (cycleCoords X i z).support, m x.1 * n x.1,
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ?_,?_⟩
  · obtain ⟨x,hx⟩ := pos
    have hi := Cycles.codim hx.ne'
    refine ⟨⟨x,hi⟩, Finsupp.mem_support_iff.mpr hx.ne', Nat.mul_pos ?_ (hn x)⟩
    change 0 < (z.coeff x).toNat; omega
  · conv => lhs; rw [← cycle_sum z]
    rw [map_sum, Finset.sum_mul, map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hi : cod X x = i := by exact_mod_cast (coheight_eq X _).symm.trans x.property
    have hd : d-i = dimZ X x := by have := dimension_eq p.dim x; omega
    rw [coeff, natCast_zsmul, map_nsmul, smul_mul_assoc, map_nsmul, totalCycle_prime,
      hd, e, Nat.cast_mul, nsmul_eq_mul]

lemma hyper_mix (p : PC X d) (L : X.X.Line) (hL : L.IsVeryAmple X.π)
    {ι : Type} (f : X.X ⟶ PSpace ι)
    (nf : ¬∃ g : Sp k ⟶ PSpace ι, f = X.π ≫ g) :
    ∃ n : ℕ, 0 < n ∧ t X (H.cTotal c X (f.lineMap (PSpace.O1 ι)) *
      H.cTotal c X L ^ (d-1)) = (n : E) := by
  obtain ⟨x,g⟩ := p.generic
  obtain ⟨s,hs,hn,hz⟩ := exists_cutting_coord p f nf x
  obtain ⟨I,he,hI,y,hy⟩ := cutting_ideal p g hs hn hz
  rw [r.c_divisor p.sp g _ _ hs hn _ he]
  refine r.effective_degree p _ (fun _ => ?_) ?_ L hL
  · rw [fundamental_coeff]; split <;> simp
  · obtain ⟨z,_,hz⟩ := exists_maximal_ge hy
    refine ⟨z, ?_⟩
    rw [fundamental_coeff, ite_eq_left ⟨by simpa using hI.coheight hz,hz⟩,
      Int.natCast_pos, ← colength]
    exact ENat.toNat_pos (colength_pos.mpr hz.1).ne' (colength_lt_top hz).ne

end Tracing

/-! ## Cycle theorem -/

lemma Core.strong [CharZero E] [CycleIntersection] [ChernIdentities.{u}] [TraceThm.{u}]
    [ProjectiveBundles] [Cutting] (r : H.Core c t) : H.Strong c t where
  __ := r
  __ := r.theory
  ch_classes hx i e := (incl_mem_alg_iff _).mp (r.ch_alg hx i e)
  fundamental := r.fundamental
  unit_prime hx x h := by
    refine r.generic hx ?_
    exact Set.eq_univ_of_forall fun y => specializes_iff_mem_closure.mp (h y)
  prime_ne_zero := r.prime_ne_zero
  hyper_pow hx conn _ hd L hL := r.hyper_pow ⟨hx,conn,hd⟩ hL
  hyper_mix hx conn _ hd L hL _ _ f nf := r.hyper_mix ⟨hx,conn,hd⟩ L hL f nf

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u

theorem CycleThm.assemblyStep [CycleIntersection] [ProjectiveBundles] [ChernIdentities.{u}]
    [TraceThm.{u}] [Cutting] [Transverse] : CycleThm.{u} where
  strong H c o := by
    obtain ⟨_,r⟩ := o.core
    exact H.strong_canonical c r.strong

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
