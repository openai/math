module

public import OAI.NumberTheory.Langlands.LatticeModifications.Statistic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Deriv

/-!
# Well-definedness & displacement secants
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Topology

namespace PressureStat

variable {I : Type*} {X : I → Type*} {A : Type*} (U : UFrame I)
  (L : A → ∀ i, X i → ℝ)
  (m : ∀ i, Statistic (X i))

/-- Side conditions for well-definedness. -/
structure Regular : Prop where
  boxed : ∀ a, ∀ᶠ i in U.f, Boxed (L a i)
  reached (a : A) :
    ∃ r ≤ pressure U L m, Tendsto (fun i => (m i).mean (L a i)) U.f (𝓝 r)
  sharp : ∀ c < pressure U L m, ∃ a r, c < r ∧ Tendsto (fun i => (m i).mean (L a i)) U.f (𝓝 r)

variable {U L}

lemma Reports.regular [∀ i, Nonempty (X i)] {p}
    (h : Reports U L p) : Regular U L m :=
  ⟨h.boxed,(h.mean_dense m).1,(h.mean_dense m).2⟩

end PressureStat

/-- Subadditivity on bounded inputs. E.g. additive means. -/
def Statistic.Fair {X} (m : Statistic X) : Prop :=
  ∀ {f g}, Boxed f → Boxed g → m.mean (f+g) ≤ m.mean f + m.mean g

lemma Statistic.pin_fair {X} (x : X) : (Statistic.pin x).Fair :=
  fun _ _ => le_rfl

variable {X : Type*} in
lemma Boxed.mul {f : X → ℝ} {c : ℝ} (h : Boxed f) (hc : 0 ≤ c) :
    Boxed (fun x => c * f x) :=
  let ⟨_,_,h⟩ := h
  ⟨_,_,fun x => ⟨mul_le_mul_of_nonneg_left (h x).1 hc, mul_le_mul_of_nonneg_left (h x).2 hc⟩⟩

variable {X : Type*} in
lemma Boxed.add {f g : X → ℝ} (hf : Boxed f) (hg : Boxed g) : Boxed (f+g) :=
  let ⟨_,_,f⟩ := hf
  let ⟨_,_,g⟩ := hg
  ⟨_,_,fun x => ⟨add_le_add (f x).1 (g x).1,add_le_add (f x).2 (g x).2⟩⟩

namespace PressureStat

variable {I : Type*} {X : I → Type*} [∀ i, Nonempty (X i)] {A : Type*} {U : UFrame I}
  {m : ∀ i, Statistic (X i)}

theorem convex_pressure {L : ℝ → A → ∀ i, X i → ℝ}
    {p : ℝ → (∀ i, X i) → ℝ}
    (h : ∀ t, Reports U (L t) (p t)) (hm : ∀ i, (m i).Fair)
    (hc : ∀ a x, ConvexOn ℝ Set.univ (fun t => seen U (L t) a x)) :
    ConvexOn ℝ Set.univ (fun t => pressure U (L t) m) := by
  refine ⟨convex_univ, ?_⟩
  intro t _ u _ c d hp hq e
  simp only [smul_eq_mul]
  let v := c * t + d * u
  by_contra! no
  obtain ⟨a,r,hr,tr⟩ := ((h v).regular m).sharp _ no
  obtain ⟨b,hb,tb⟩ := ((h t).regular m).reached a
  obtain ⟨g,hg,tg⟩ := ((h u).regular m).reached a
  have : c*b + d*g < r :=
    (add_le_add (mul_le_mul_of_nonneg_left hb hp)
      (mul_le_mul_of_nonneg_left hg hq)).trans_lt hr
  obtain ⟨δ,hδ,eδ⟩ := exists_between (sub_pos.mpr this)
  refine eδ.not_ge (le_of_tendsto (tr.sub
    ((tb.const_mul c).add (tg.const_mul d))) ?_)
  have hv : ∀ᶠ i in U.f, ∀ x, L v a i x - (c * L t a i x + d * L u a i x) ≤ δ := by
    refine U.eventually_forall.mpr fun x =>
      (((h v).tendsto a x).sub ((((h t).tendsto a x).const_mul c).add
        (((h u).tendsto a x).const_mul d))).eventually (ge_mem_nhds
          ((sub_nonpos.mpr ?_).trans_lt hδ))
    exact (hc a x).2 trivial trivial hp hq e
  filter_upwards [(h t).boxed a, (h u).boxed a, (h v).boxed a, hv] with i T U V H
  rw [← (m i).scale T hp, ← (m i).scale U hq]
  exact le_trans (sub_le_sub le_rfl (hm i (T.mul hp) (U.mul hq)))
    ((m i).sub_le V ((T.mul hp).add (U.mul hq)) H)

end PressureStat

lemma rank_bound {f : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ f) {x C : ℝ}
    (h : ∀ d, 0 < d → f x - f (x - d) ≤ d * C) :
    ∃ r ≤ C, HasDerivWithinAt f r (Set.Iio x) x := by
  have hx : x ∈ interior Set.univ := by simp
  refine ⟨_,?_,hc.hasDerivWithinAt_leftDeriv_of_mem_interior hx⟩
  rw [hc.leftDeriv_eq_sSup_slope_of_mem_interior hx]
  refine csSup_le ⟨_,x-1,⟨trivial,sub_lt_self x zero_lt_one⟩,rfl⟩ ?_
  rintro _ ⟨y,⟨_,hy⟩,rfl⟩
  rw [slope_comm, slope_def_field, div_le_iff₀' (sub_pos.mpr hy)]
  simpa only [sub_sub_cancel] using h _ (sub_pos.mpr hy)

end OAI.NumberTheory.Langlands.LatticeModifications
