module

public import OAI.NumberTheory.ShaAV.Projectivize.Image
import Mathlib.Tactic.Abel

/-!
# Regularity of operations

We give subtraction formulas at each pair of points. Recover suitable
translate-chart coordinates on both inputs, use chart regularity for
the difference, then a panel formula to get the output coordinates.
Besides being correct at the given pair, the formula will be correct
for generic inputs (on the iterated generic filter), since both inputs
and their difference are then in the requisite charts. This suffices
by the regularity criterion.
-/

public section

namespace SAV.Projectivize.Chart.Coordinates

open Filter
open MvPolynomial hiding X

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
variable {B : Chart G} (T : Coordinates B)

private def funcs (X : PV) (x : X) (y : X) (i : {f // X.RegAt x f}) : ℂ := i.1 y

private lemma recover {X : PV} (x : X) {l : Filter X} {u : X → G}
    (hu : Tendsto u l B.generic) (hr : X.Reg T.pv u) :
    ∃ a, (∀ᶠ y in pure x ⊔ l, u y + a ∈ B.U) ∧
      ∀ i, FracAt (poly (funcs X x)) x (pure x ⊔ l) (fun y => B.c (u y + a) i) := by
  obtain ⟨a, ha, h⟩ := T.decode (u x)
  have hm : ∀ᶠ y in pure x ⊔ l, u y + a ∈ B.U :=
    eventually_sup.mpr ⟨ha, hu.eventually ((B.tendsto_translate a).eventually B.generic_U)⟩
  refine ⟨a, hm, fun i => ?_⟩
  obtain ⟨p, q, hq, e⟩ := h i
  let k := T.pv.lead (u x)
  have hk : T.pv.coord (u x) k = 1 := T.pv.coord_lead _
  let d (y : X) := T.pv.aff (u y) k
  have hd (j) : FracAt (poly (funcs X x)) x (pure x ⊔ l) (fun y => d y j) :=
    FracAt.var (c := funcs X x)
      ⟨_, (T.pv.regAt_aff (hk.trans_ne one_ne_zero) j).comp hr⟩
  apply FracAt.cancel le_sup_left (FracAt.evals hd q)
  · have ex : d x = T.e (u x) := by
      funext j
      unfold d PV.aff
      rw [hk, div_one]
    rwa [ex]
  · apply (FracAt.evals hd p).congr
    filter_upwards [hm] with y hy
    rw [Pi.mul_apply, show d y = (T.pv.coord (u y) k)⁻¹ • T.e (u y) from
      funext fun _ => div_eq_inv_mul ..]
    exact (e _ hy _).symm

private lemma formula {X : PV} (x : X) {l : Filter X} {u v : X → G}
    (ru : X.Reg T.pv u) (rv : X.Reg T.pv v)
    (hu : Tendsto u l B.generic) (hv : Tendsto v l B.generic)
    (hw : Tendsto (fun y => u y - v y) l B.generic) :
    Formula (Y := T.pv) (fun y => u y - v y) x l := by
  obtain ⟨a, ha, fu⟩ := T.recover x hu ru
  obtain ⟨b, hb, fv⟩ := T.recover x hv rv
  obtain ⟨c, hc⟩ := B.move (u x - v x)
  obtain ⟨P, hp, hP⟩ := T.panel _ _ hc
  have hm : ∀ᶠ y in pure x ⊔ l, u y - v y + c ∈ B.U :=
    eventually_sup.mpr ⟨hc, hw.eventually ((B.tendsto_translate c).eventually B.generic_U)⟩
  have fw := B.sub_frac (le_sup_left (a := pure x)) ha hb hm (b - a + c)
    (by intro y; abel) fu fv
  exact formula_of_frac (c := funcs X x) (fun i => i.2)
    (v := fun y i => eval (B.c (u y - v y + c)) (P i)) hp
    (hm.mono fun _ h => hP _ h) (fun i => FracAt.evals fw (P i))

lemma reg_sub : (T.pv.prod T.pv).Reg T.pv (fun z => z.1 - z.2) := by
  haveI : (B.generic.curry B.generic).NeBot := by
    refine ⟨fun h => ?_⟩
    have he : ∀ᶠ _ in B.generic.curry B.generic, False := by rw [h]; simp
    obtain ⟨_, h⟩ := (eventually_curry_iff.mp he).exists
    exact h.exists.choose_spec
  refine reg_of_formula (curry_nhds T.generic T.generic) (fun z =>
    T.formula z (T.pv.reg_fst T.pv) (T.pv.reg_snd T.pv) ?_ ?_ ?_)
  all_goals refine tendsto_iff_eventually.mpr fun _ h => eventually_curry_iff.mpr ?_
  · exact h.mono fun _ hx => .of_forall fun _ => hx
  · exact .of_forall fun _ => h
  · exact .of_forall fun x => (B.tendsto_leftSub x).eventually h

lemma reg_neg : T.pv.Reg T.pv (fun x => -x) := by
  simpa only [Function.comp_def, id_eq, zero_sub] using
    T.reg_sub.comp ((PV.Reg.const T.pv T.pv 0).pair (.id T.pv))

lemma reg_add : (T.pv.prod T.pv).Reg T.pv (fun z => z.1 + z.2) := by
  simpa only [Function.comp_def, sub_neg_eq_add] using
    T.reg_sub.comp ((T.pv.reg_fst T.pv).pair (T.reg_neg.comp (T.pv.reg_snd T.pv)))

end SAV.Projectivize.Chart.Coordinates
