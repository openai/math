module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Center
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Translations
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.State.State
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic
import Mathlib.Tactic.Linarith

/-!
# A chart on centered translations

We use the compact space of lattice-hom states of the translation group.
The rank functional is in their closed convex hull by Krein-Milman,
so we can measure them with a mean that recovers rank.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set

universe u

/-- Like `Ensemble`, in a variable universe. -/
structure WideEnsemble where
  space : Type u
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [t2 : T2Space space]
  mean : Mean space
  full : mean.Full

attribute [instance] WideEnsemble.top WideEnsemble.compact WideEnsemble.t2

private theorem mean_realization {G : Type u} (K : Set (G → ℝ)) (hK : IsCompact K)
    (v : G → ℝ) (hv : v ∈ closure (convexHull ℝ K)) :
    ∃ (E : WideEnsemble.{u}) (q : E.space → G → ℝ),
       Continuous q ∧ (∀ ω, q ω ∈ K) ∧ ∀ x, E.mean.expect (fun ω => q ω x) = v x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let eval (x : G) (w : K) := w.val x
  have ce (x) : Continuous (eval x) := (continuous_apply x).comp continuous_subtype_val
  let f (m : Mean K) x := m.expect (eval x)
  have cf : Continuous f := continuous_pi fun x => Mean.continuous_expect (eval x)
  have cv : Convex ℝ (range f) := by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩ a b ha hb hab
    refine ⟨m.mix n b ⟨hb,by linarith⟩, ?_⟩
    have : 1 - b = a := by linarith
    funext x
    unfold f
    erw [Mean.expect_mix,this]
    rfl
  have sub : K ⊆ range f :=
    fun x hx => ⟨Mean.point ⟨x,hx⟩, funext fun y => Mean.expect_point _ (ce y)⟩
  obtain ⟨m,hm⟩ := closure_minimal (convexHull_min sub cv)
    (isCompact_range cf).isClosed hv
  obtain ⟨n,full,hn⟩ := m.on_support
  refine ⟨{ space := m.support, mean := n, full }, fun w => w.val.val,
    continuous_subtype_val.comp continuous_subtype_val,
    fun w => w.val.property, fun x => ?_⟩
  have he := n.expect_map _ continuous_subtype_val (ce x)
  rw [hn] at he
  exact he.symm.trans (congrFun hm x)

private theorem linear_on_reals (f : ℝ →+ ℝ) (mono : Monotone f)
    (one : f 1 = 1) (x : ℝ) : f x = x := by
  have q (r : ℚ) : f r = r := by
    simpa [one] using map_rat_smul f r (1 : ℝ)
  rcases lt_trichotomy (f x) x with l|eq|l
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn l
    exact (hr.not_ge ((q r).symm.trans_le (mono hr'.le))).elim
  · exact eq
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn l
    exact (hr'.not_ge ((mono hr.le).trans_eq (q r))).elim

open Translations State

variable {L : Type u} [Lattice L] [Ranked L] [Window L]
variable {I : Type*}

/-- A chart on a family of commuting centered automorphisms. -/
theorem center_chart (o : L) (g : I → L ≃o L)
    (hg : ∀ i, Center (g i)) (comm : ∀ i j, Commute (g i) (g j)) :
    ∃ (E : WideEnsemble.{u}) (C : Chart o E.mean), ∀ i, ∃ f, C.Moves (g i) f := by
  let S := range g
  let e := constant S 1
  have ep : 0 ≤ e := (le_iff _ _ o).mpr (le_roll zero_le_one _)
  have bound : UnitBound e := by
    intro x
    obtain ⟨r,hr⟩ := reach (x.act o) o
    obtain ⟨n,hn⟩ := exists_nat_gt r
    refine ⟨n,(le_iff _ _ o).mpr ?_⟩
    unfold e
    rw [← map_nsmul, constant_act,nsmul_eq_mul,mul_one]
    exact hr.trans (roll_mono hn.le _)
  let v := value S o
  have hv : (v : Translations S → ℝ) ∈ states e := by
    refine ⟨map_add v, fun x h => sub_nonneg.mpr (rk_mono ((le_iff _ _ o).mp h)), ?_⟩
    change rk (roll 1 o) - rk o = 1
    rw [rk_roll,add_sub_cancel_left]
  let K := states e ∩ {w | ∀ x y, w (x ⊓ y) = w x ⊓ w y}
  have hK : IsCompact K := by
    apply (State.compact bound).inter_right
    simp only [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    have c (a) : Continuous (fun w : Translations S → ℝ => w a) := continuous_apply _
    exact isClosed_eq (c _) ((c x).min (c y))
  have ek : (states e).extremePoints ℝ ⊆ K :=
    fun _ h => ⟨h.1, extreme_inf ep h⟩
  rw [← closure_convexHull_extremePoints (State.compact bound) (State.convex e)] at hv
  obtain ⟨E,q,cq,hq,eq⟩ := mean_realization K hK v
    (closure_mono (convexHull_mono ek) hv)
  let eval a ω := q ω a
  let p ω := State.hom (hq ω).1
  let C : Chart o E.mean := {
    reads := fun x f => ∃ a : Translations S, x = a.act o ∧ f = eval a
    full := E.full
    base := ⟨0,rfl,funext fun ω => (map_zero (p ω)).symm⟩
    continuous := by
      rintro _ _ ⟨a,rfl,rfl⟩
      exact (continuous_apply a).comp cq
    rk_eq := by
      rintro _ _ ⟨a,rfl,rfl⟩
      exact (eq a).symm
    shift := by
      rintro _ _ ⟨a,rfl,rfl⟩ t
      refine ⟨constant S t + a,rfl,?_⟩
      funext ω
      have ct : p ω (constant S t) = t :=
        linear_on_reals ((p ω).comp (constant S))
          ((mono (hq ω).1).comp (show Monotone (constant S) from fun _ _ h => roll_mono h))
          (hq ω).1.2.2 t
      change p ω a + t = p ω (constant S t + a)
      rw [map_add,ct,add_comm]
    inf := by
      rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
      exact ⟨a ⊓ b, (inf_act ..).symm, funext fun ω => ((hq ω).2 a b).symm⟩
    sup := by
      rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
      refine ⟨a ⊔ b,(sup_act ..).symm,?_⟩
      funext ω
      change p ω a ⊔ p ω b = p ω (a ⊔ b)
      rw [← neg_inj, neg_sup, ← map_neg, ← map_neg, ← map_neg, neg_sup]
      exact ((hq ω).2 _ _).symm }
  refine ⟨E,C,fun i => ?_⟩
  let a : Translations S := ofMem (g i) (mem_range_self _) (hg i)
    (by rintro _ ⟨j,rfl⟩; exact comm j i)
  refine ⟨eval a, ?_, ?_⟩
  · rintro _ _ ⟨b,rfl,rfl⟩
    refine ⟨a+b,rfl,?_⟩
    funext ω
    change p ω b + p ω a = p ω (a+b)
    rw [map_add,add_comm]
  · rintro _ _ ⟨b,rfl,rfl⟩
    refine ⟨-a+b,rfl,?_⟩
    funext ω
    change p ω b - p ω a = p ω (-a+b)
    rw [map_add,map_neg,sub_eq_neg_add]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
