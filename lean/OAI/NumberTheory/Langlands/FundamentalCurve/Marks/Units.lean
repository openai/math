module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Chart

/-!
# Units approximating signed orders

`fc:topos:units`. A unit means, as in the text, a section over the chart,
not a global unit. This works even at any chosen test, since it only
uses the scalar sandwich rule at that test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites Display TopologicalSpace
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X] {k : Type} [CommRing k] {D : Display k}
variable {M : Marks X D} {s : Compacts X} {T : D.Test}

namespace Law

/-- Restriction corollary, third part. Applies to every gate by the ordinary membership
and divisibility criteria; in particular to narrow gates given by `sandwich`.
Consequently also after any base change; patch and basic open pull back literally. -/
theorem socket (h : M.Law) {a b} {d}
    (i : d ∈ (M.ord a).on T) (j : ∀ x ∈ (M.ord b).on T, d ∣ x) :
    (M.patch b.foot).on T ≤ PrimeSpectrum.basicOpen d ∧
      PrimeSpectrum.basicOpen d ≤ (M.patch a.foot).on T := by
  rw [← h.patch, ← h.patch]
  exact ⟨(affD_mono (show _ ≤ Ideal.span {d} from
    fun x m => Ideal.mem_span_singleton.mpr (j _ m))).trans_eq (affD_span_singleton d),
    basicOpen_le_affD i⟩

end Law

namespace Fracs

variable (h : M.Fracs)
variable {f g e : C_c(X, ℝ)}

/-- Lower multiplier bracket. -/
abbrev AtLeast (M : Marks X D) {s} (T : D.Test)
    (x : (M.patch s).sections T) (f : C_c(X, ℝ)) :=
  (M.m0 s).Multiplies (M.frac s f) T x

local notation "B" => Patch.sections (patch M s) T

include h

theorem atLeast_mul {x y : B} (hf : tsupport f ⊆ (s : Set X)) (hg : tsupport g ⊆ (s : Set X))
    (p : AtLeast M T x f) (q : AtLeast M T y g) : AtLeast M T (x * y) (f + g) := by
  have l := p.mul_both q
  rw [h.m0_idem, ← h.frac_add hf hg] at l
  exact l

theorem atLeast_of_multiplies {x : B} (hf : tsupport f ⊆ (s : Set X))
    (p : (M.frac s f).Multiplies 1 T x) :
    AtLeast M T x (-f) := by
  have l := p.mul_right (M.frac s (-f))
  rw [(h.pair hf).mul_eq, one_mul] at l
  exact l

private theorem step (hf : tsupport f ⊆ (s : Set X)) (hg : tsupport g ⊆ (s : Set X))
    (nf : 0 ≤ f) (ng : 0 ≤ g)
    (hi : ∀ x ∈ tsupport f, f x < g x) :
    ∃ (u : Bˣ) (d : T.base.unop), algebraMap _ B d = u ∧
      AtLeast M T u.val f ∧ AtLeast M T (u⁻¹).val (-g) := by
  let a := Pattern.bulge ⊥ f
  let b := Pattern.bulge ⊥ g
  have ca : a.carrier = tsupport f := Set.empty_union _
  have cb : b.carrier = tsupport g := Set.empty_union _
  have af : ∀ x, a x = f x := Pattern.bulge_of_nonneg _ nf
  have bg : ∀ x, b x = g x := Pattern.bulge_of_nonneg _ ng
  have env : a.Envelope b :=
    ⟨⟨Pattern.continuous_bulge .., by rw [cb, show (b : X → ℝ) = g from funext bg]⟩,
     fun x hx => by rw [af,bg]; exact hi x (ca ▸ hx)⟩
  obtain ⟨d,i,j⟩ := h.sandwich T env
  have hd : IsUnit (algebraMap _ B d) :=
    Reg.isUnit_algebraMap_iff.mpr ((h.patch_anti (show b.foot ≤ s from cb.subset.trans hg) T).trans
      (h.socket i j).1)
  refine ⟨hd.unit, d, rfl, ?_, h.atLeast_of_multiplies hg ?_⟩
  · have e : M.pos s a * M.m0 s = M.frac s f := by
      rw [h.frac_of_repr (a := a + Pattern.baseOn s), h.pos_add]
      · rw [Pattern.foot_add]
        exact sup_eq_right.mpr (show a.foot ≤ s from ca.subset.trans hf)
      · intro x
        exact (add_zero _).trans (af x)
    exact Frac.Multiplies.of_mem (Eqn.mem_frac_of_mem i) e.le
  · rw [h.frac_nonneg hg ng]
    refine Eqn.frac_multiplies.mpr fun x m => ?_
    have le : b ≤ Pattern.bulge s g := ⟨Set.union_subset_union bot_le le_rfl, fun _ => le_rfl⟩
    obtain ⟨z,rfl⟩ := j x ((h.anti le T) m)
    rw [map_mul, ← mul_assoc, show (hd.unit⁻¹).val * algebraMap _ B d = 1 from hd.unit.inv_mul, one_mul]
    exact Frac.algebraMap_mem_one _

omit h in
private theorem add_sub (hf : tsupport f ⊆ (s : Set X)) (he : tsupport e ⊆ (s : Set X)) :
    tsupport ⇑(f+e) ⊆ (s : Set X) :=
  (tsupport_add _ _).trans (Set.union_subset hf he)

omit h in
private theorem neg_sub (hf : tsupport f ⊆ (s : Set X)) :
    tsupport ⇑(-f) ⊆ (s : Set X) :=
  (tsupport_neg _).subset.trans hf

/-- Positive order unit approximation with exact forward lower bound.
Take `e := ε • ρ` in manuscript notation. -/
theorem units_nonneg (hf : tsupport f ⊆ (s : Set X)) (he : tsupport e ⊆ (s : Set X))
    (nf : 0 ≤ f) (ne : 0 ≤ e) (hi : ∀ x ∈ tsupport f, 0 < e x) :
    ∃ (u : Bˣ) (d : T.base.unop), algebraMap _ B d = u ∧
      AtLeast M T u.val f ∧ AtLeast M T (u⁻¹).val (-f-e) := by
  rw [show -f-e = -(f+e) by abel]
  exact h.step hf (add_sub hf he) nf (add_nonneg nf ne)
    (fun x hx => lt_add_of_pos_right _ (hi x hx))

theorem units (hf : tsupport f ⊆ (s : Set X)) (he : tsupport e ⊆ (s : Set X))
    (ne : 0 ≤ e) (hi : ∀ x ∈ tsupport f, 0 < e x) :
    ∃ u : Bˣ, AtLeast M T u.val (f-e) ∧ AtLeast M T (u⁻¹).val (-f-e) := by
  have pa : tsupport ⇑(f⁺) ⊆ tsupport f := closure_mono fun x hx z =>
    hx (max_eq_right z.le)
  have pb : tsupport ⇑(f⁻) ⊆ tsupport f := closure_mono fun x hx z =>
    hx (max_eq_right (neg_nonpos.mpr z.ge))
  have a := pa.trans hf
  have b := pb.trans hf
  obtain ⟨u,_,_,x,y⟩ := h.step (T := T) a (add_sub a he)
    (posPart_nonneg _) (add_nonneg (posPart_nonneg _) ne)
    (fun _ hx => lt_add_of_pos_right _ (hi _ (pa hx)))
  obtain ⟨v,_,_,w,z⟩ := h.step (T := T) b (add_sub b he)
    (negPart_nonneg _) (add_nonneg (negPart_nonneg _) ne)
    (fun _ hx => lt_add_of_pos_right _ (hi _ (pb hx)))
  refine ⟨u * v⁻¹, ?_, ?_⟩
  · rw [show f-e = f⁺ + -(f⁻ + e) by
      rw [← sub_eq_add_neg, ← sub_sub, posPart_sub_negPart]]
    exact h.atLeast_mul a (neg_sub (add_sub b he)) x z
  · rw [mul_inv_rev,inv_inv, show -f-e = f⁻ + -(f⁺ + e) by
      rw [← sub_eq_add_neg, ← sub_sub, ← _root_.neg_sub f⁺ f⁻, posPart_sub_negPart]]
    exact h.atLeast_mul b (neg_sub (add_sub a he)) w y

theorem frac_union {t : Compacts X} (hf : tsupport f ⊆ (s : Set X)) (hg : tsupport g ⊆ (t : Set X)) :
    M.frac (s ⊔ t) (f+g) =
      (M.frac s f).image (h.patch_anti le_sup_left) *
      (M.frac t g).image (h.patch_anti le_sup_right) := by
  have i := congrArg (·.image (h.patch_anti (le_sup_left (b := t)))) (h.clip hf)
  have j := congrArg (·.image (h.patch_anti (le_sup_right (a := s)))) (h.clip hg)
  rw [Frac.image_mul, m0_eq, Frac.image_frac] at i j
  have e : M.m0 (s ⊔ t) =
      (M.m s).frac (M.patch (s ⊔ t)) * (M.m t).frac (M.patch (s ⊔ t)) :=
    (congrArg (M.pos _) (show Pattern.baseOn (s ⊔ t) = Pattern.baseOn s + Pattern.baseOn t from
       Pattern.ext' rfl fun _ => (zero_add _).symm)).trans (h.pos_add _ _ _)
  rw [h.frac_add (hf.trans Set.subset_union_left) (hg.trans Set.subset_union_right),
    h.frac_monoSet hf le_sup_left, h.frac_monoSet hg le_sup_right, mul_mul_mul_comm,
    h.m0_idem,e,mul_comm,mul_mul_mul_comm,i,j]

end Fracs
end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
