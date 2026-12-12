module

public import OAI.NumberTheory.Transcendence.Modularity.Raise.Lattice

/-!
# Integral incidence

Columns of the pair of traces (second with minus sign) are differences
of unit vectors. Thus complex boundaries that are integral already
bound integral chains.

We spell out a short proof of this graph fact using representatives
modulo integral boundaries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

open Classical

/-- Coordinate unit function. -/
def unit {V : Type} (i : V) : V → ℂ :=
  fun j => if j = i then 1 else 0

lemma integral_unit {V : Type} (i j : V) : Integral p (unit i j) := by
  unfold unit; split
  · exact Integral.one _
  · exact Integral.zero _

theorem saturated {V : Type} [Finite V]
    (good : (V → ℂ) → Prop) (zero : good 0)
    (add : ∀ {x y}, good x → good y → good (x + y))
    (neg : ∀ {x}, good x → good (-x))
    (smul : ∀ {a x}, Integral p a → good x → good (a • x))
    {z : V → ℂ}
    (sp : z ∈ Submodule.span ℂ
      {d | good d ∧ ∃ i j, d = unit i - unit j})
    (int : ∀ i, Integral p (z i)) : good z := by
  let r : Setoid V :=
    { r := fun i j => good (unit i - unit j)
      iseqv :=
        ⟨fun i => by rw [sub_self]; exact zero,
          fun h => by simpa only [neg_sub] using neg h,
          fun h k => by simpa only [sub_add_sub_cancel] using add h k⟩ }
  let rep (i) := (Quotient.mk r i).out
  cases nonempty_fintype V
  let F : Module.End ℂ (V → ℂ) :=
    ∑ i, (LinearMap.proj i).smulRight (unit i - unit (rep i))
  have app x : F x = ∑ i, x i • (unit i - unit (rep i)) :=
    LinearMap.sum_apply ..
  have single i : F (unit i) = unit i - unit (rep i) := by
    rw [app, Finset.sum_eq_single i]
    · rw [show unit i i = 1 by simp [unit], one_smul]
    · intro j _ h; rw [show unit i j = 0 from ite_eq_right h, zero_smul]
    · simp
  have eq (x) (hx : x ∈ Submodule.span ℂ
      {d | good d ∧ ∃ i j, d = unit i - unit j}) : F x = x := by
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨g, i, j, rfl⟩ := hm
      have : rep i = rep j := congrArg Quotient.out (Quotient.sound g)
      rw [map_sub, single, single, this, sub_sub_sub_cancel_right]
    | zero => exact map_zero _
    | add _ _ _ _ e f => rw [map_add, e, f]
    | smul _ _ _ e => rw [map_smul, e]
  rw [← eq z sp, app]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ =>
    smul (int i) (Quotient.exact (s := r) (Quotient.out_eq _).symm)

variable {D : Definite S} {J : Subgroup (DAd S)} (co : J.IsCO)

abbrev Points (D : Definite S) (J : Subgroup (DAd S)) := Orb (Space D) J

def delta (t : Points D J) : D.aut :=
  ((B.fixedEquiv co.isOpen).symm (unit t)).val

lemma fixed_delta (t : Points D J) : delta co t ∈ D.aut.Fixed J :=
  ((B.fixedEquiv co.isOpen).symm (unit t)).property

lemma eval_delta (t : Points D J) (x) : B.eval x (delta co t) = unit t (Orb.mk J x) := rfl

lemma whole_delta (t : Points D J) : Whole p (delta co t) :=
  fun _ => integral_unit _ _

def coord (t : Points D J) : D.aut →ₗ[ℂ] ℂ := B.eval t.out

lemma mk_out (t : Points D J) : Orb.mk J t.out = t := Quotient.out_eq _

lemma coord_delta (t s : Points D J) : coord t (delta co s) = unit s t := by
  rw [coord, eval_delta, mk_out]

lemma eval_eq {v : D.aut} (hv : v ∈ D.aut.Fixed J) {x y}
    (e : Orb.mk J x = Orb.mk J y) : B.eval x v = B.eval y v := by
  obtain ⟨a, ha, rfl⟩ := Orb.mk_eq_mk.mp e
  exact (B.mem_fixed.mp hv a ha x).symm

lemma coord_mk {v : D.aut} (hv : v ∈ D.aut.Fixed J) (x) :
    coord (Orb.mk J x) v = B.eval x v :=
  eval_eq hv (mk_out _)

lemma expand [Fintype (Points D J)] {v : D.aut} (hv : v ∈ D.aut.Fixed J) :
    ∑ t, coord t v • delta co t = v := by
  refine B.ext fun x => ?_
  change B.eval x _ = B.eval x v
  rw [map_sum, Finset.sum_eq_single (Orb.mk J x)]
  · rw [map_smul, coord_mk hv, eval_delta, unit, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro s _ ne; rw [map_smul, eval_delta, unit, ite_eq_right (Ne.symm ne), smul_zero]
  · simp

lemma move [Finite (Points D J)] {g}
    (hg : ∀ v ∈ D.aut.Fixed J, D.aut.ρ g v ∈ D.aut.Fixed J) (x) :
    D.aut.ρ g (delta co (Orb.mk J x)) = delta co (Orb.mk J (g • x)) := by
  let f (t : Points D J) := Orb.mk J (g⁻¹ • t.out)
  have eq y : f (Orb.mk J y) = Orb.mk J (g⁻¹ • y) := by
    let t := Orb.mk J (g⁻¹ • y)
    have e : unit t (f (Orb.mk J y)) = unit t t :=
      eval_eq (hg _ (fixed_delta co t)) (mk_out _)
    simpa [unit] using e
  have surj : Function.Surjective f := fun t =>
    ⟨Orb.mk J (g • t.out), by rw [eq, inv_smul_smul, mk_out]⟩
  have inj := Finite.injective_iff_surjective.mpr surj
  refine B.ext fun y => ?_
  change unit _ (Orb.mk J (g⁻¹ • y)) = unit _ _
  have ex : f (Orb.mk J (g • x)) = Orb.mk J x := by rw [eq, inv_smul_smul]
  rw [← ex, ← eq]
  simp only [unit, inj.eq_iff]
  congr!

private lemma nw (q : Primes) (j : ℕ) :
    n q j * w q ∈ K q ∧ n q j * w q ∉ I q := by
  have ni : n q j ∈ I q :=
    (n_mem_K0 ..).mpr ((mem_O ..).mp (natCast_mem (GLq.O q) j))
  refine ⟨(K q).mul_mem (K0_le _ _ ni) (w_mem_K q), fun e => ?_⟩
  have wi := (I q).mul_mem_cancel_left ni |>.mp e
  simpa [not_le.mpr (r_lt q)] using ((mem_K0 ..).mp wi).2

variable [Hecke]
variable {h : q ∉ S} (hj : Full h J) (neat : Neat (Space D) J)

include neat in
lemma bt_delta (x) :
    bt D.aut h (delta hj.edge_co (Orb.mk _ x)) = delta hj.co (Orb.mk _ x) := by
  let d := delta hj.edge_co (Orb.mk _ x)
  have fixed : bt D.aut h d ∈ D.aut.Fixed J :=
    hj.bd_vertex (fixed_delta _ _) false
  have aux (y) (hy : Orb.mk J y = Orb.mk J x → y = x) :
      B.eval y (bt D.aut h d) = unit (Orb.mk J x) (Orb.mk J y) := by
    have van (g) (hg : g ∈ J) (e : Orb.mk (edge q J) (g⁻¹ • y) = Orb.mk _ x) :
        y = x ∧ g ∈ edge q J := by
      obtain ⟨a, ha, E⟩ := Orb.mk_eq_mk.mp e
      rw [← mul_smul] at E
      have m := J.mul_mem ha.1 (J.inv_mem hg)
      obtain rfl := hy (Orb.mk_eq_mk.mpr ⟨_, m, E⟩)
      obtain rfl := mul_inv_eq_one.mp (neat _ _ m E)
      exact ⟨rfl, ha⟩
    have bt : bt D.aut h d = d +
        ∑ j : Fin q, D.aut.ρ (sg h (n q j.val * w q)) d :=
      trI_apply (here D.aut h) d
    rw [bt, map_add, map_sum, Finset.sum_eq_zero, add_zero]
    · change unit _ _ = _
      by_cases e : Orb.mk J y = Orb.mk J x
      · rw [hy e]; simp [unit]
      · rw [unit, unit, ite_eq_right e, ite_eq_right]
        intro f
        have yx := (van _ J.one_mem (by rwa [inv_one, one_smul])).1
        exact e (congrArg _ yx)
    · intro j _
      let g := sg h (n q j.val * w q)
      change unit (Orb.mk (edge q J) x) (Orb.mk _ (g⁻¹ • y)) = 0
      refine ite_eq_right fun e => (nw q j.val).2 ?_
      have : DAd.split S q g ∈ I q :=
        (van _ (hj.single (nw q j.val).1) e).2.2
      rwa [show DAd.split S q g = _ from split_sg h _] at this
  refine B.ext fun y => ?_
  change B.eval y (bt D.aut h d) = unit (Orb.mk J x) (Orb.mk J y)
  by_cases e : Orb.mk J y = Orb.mk J x
  · rw [eval_eq fixed e, e]
    exact aux x (fun _ => rfl)
  · exact aux y (fun f => (e f).elim)

variable [Definite.Theory]

omit [Hecke] in
lemma fin_pts (D : Definite S) (co : J.IsCO) :
    Finite (Points D J) :=
  D.lattice.finite_orb co.isOpen

def matrix (h : q ∉ S) (J : Subgroup (DAd S)) :
    D.aut →ₗ[ℂ] (Bool × Points D J → ℂ) :=
  LinearMap.pi fun i => (coord i.2).comp (bd D.aut h i.1)

include neat in
lemma column (t : Points D (edge q J)) :
    ∃ i j, matrix h J (delta hj.edge_co t) = unit i - unit j := by
  have := fin_pts D hj.edge_co
  obtain ⟨x, rfl⟩ := Orb.mk_surjective t
  let y := sg h (W q) • x
  have m : fricke D.aut h (delta hj.edge_co (Orb.mk _ x)) =
      delta hj.edge_co (Orb.mk _ y) :=
    move _ (fun _ => hj.fricke_edge) x
  refine ⟨(false, Orb.mk J x), (true, Orb.mk J y), ?_⟩
  funext ⟨b, i⟩
  change coord i (bd D.aut h b _) = unit _ _ - unit _ _
  cases b
  · rw [bd_false, bt_delta hj neat x, coord_delta]
    simp [unit]
  · rw [bd_true, m, bt_delta hj neat y, map_neg, coord_delta]
    simp [unit]

include hj neat in
theorem whole_preimage {w : D.aut} (hw : w ∈ D.aut.Fixed (edge q J))
    (int : ∀ b, Whole p (bd D.aut h b w)) :
    ∃ x ∈ D.aut.Fixed (edge q J), Whole p x ∧ ∀ b, bd D.aut h b x = bd D.aut h b w := by
  have := fin_pts D hj.co
  have := fin_pts D hj.edge_co
  let good (z) := ∃ x ∈ D.aut.Fixed (edge q J), Whole p x ∧ matrix h J x = z
  have g : good (matrix h J w) := by
    refine saturated (p := p) good ⟨0, Submodule.zero_mem _, Whole.zero, map_zero _⟩
      ?_ ?_ ?_ ?_ (fun i => int i.1 i.2.out)
    · rintro _ _ ⟨x, h, a, rfl⟩ ⟨y, k, b, rfl⟩
      exact ⟨_, Submodule.add_mem _ h k, a.add b, map_add _ x y⟩
    · rintro _ ⟨x, h, a, rfl⟩
      exact ⟨_, Submodule.neg_mem _ h, a.neg, map_neg _ x⟩
    · rintro s _ hs ⟨x, h, a, rfl⟩
      exact ⟨_, Submodule.smul_mem _ s h, a.smul hs, map_smul _ s x⟩
    · cases nonempty_fintype (Points D (edge q J))
      rw [← expand hj.edge_co hw, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨_, fixed_delta _ _, whole_delta _ _, rfl⟩, column hj neat t⟩)
  obtain ⟨x, hx, ix, e⟩ := g
  refine ⟨x, hx, ix, fun b => B.ext fun t => ?_⟩
  exact (coord_mk (hj.bd_vertex hx b) t).symm.trans
    ((congrFun e (b, Orb.mk J t)).trans (coord_mk (hj.bd_vertex hw b) t))

end Raising
end OAI.NumberTheory.Transcendence.Modularity
