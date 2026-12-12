module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Descent.Engine

/-!
# External operations on a bridge

The elementary bridge has no spectators, and concerns the raw
tensor (no local restrictions). To use such a bridge to run the descent
engine we ask for the following external operations:

* Tensor product with a passive spectator;
* Local restrictions;
* Add a cashed-in part.

Here we handle the arithmetic and universality steps to do that.
The harness lemma `Harness.makes` reduces our task to checking
**purely geometric** postconditions on the low model, on doing
these operations, working always in the polynomial ring. This
in particular separates out the verification of cost bounds from
heights of universal polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial
open Shape hiding C
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L}
variable {O I J : Shape} {P : Type}

/-! ## Cash -/

structure Pot (L : ℕ) (r : O.Idx → MvPolynomial P ℂ) (h c : ℝ) : Prop where
  tiny (z) : Tiny (r z) h
  price (q) : Price L (eval q ∘ r) c

/-- Retired part: arbitrary polynomial substitution into a
small polynomial family of low price. -/
def Cash (T : O.Idx → Pol L) (h c : ℝ) : Prop :=
  ∃ (P : Type) (r : O.Idx → MvPolynomial P ℂ), Pot L r h c ∧
    ∃ q, eval₂Hom C q ∘ r = T

variable {h h' c c' : ℝ}

theorem Pot.relabel {Q : Type} {r : O.Idx → MvPolynomial P ℂ}
    (hr : Pot L r h c) (e : P → Q) : Pot L (rename e ∘ r) h c where
  tiny z := (hr.tiny z).relabel e
  price q := (hr.price (q ∘ e)).congr fun _ => (eval_rename ..).symm

private theorem tiny_kernel (e : I.Param O → P) (i z) :
    Tiny (Local.kernel (X (R := ℂ) ∘ e) i z) 0 :=
  (((Tiny.var _).mul_free (Tiny.var _)).mul_free (Tiny.var _)).mul_free (Tiny.var _)

theorem tiny_passive {F : I.Idx → ℂ} (hf : Passive L F h c) (i) :
    Tiny (F i) h :=
  ⟨hf.norm i, hf.integer i⟩

namespace Cash

variable {T U : O.Idx → Pol L}

theorem zero : Cash (0 : O.Idx → Pol L) h c :=
  ⟨Empty, 0, ⟨fun _ => .zero, fun _ => (Price.zero L O c).congr fun _ => (map_zero _).symm⟩,
    Empty.elim, funext fun _ => map_zero _⟩

theorem add (ht : Cash T h c) (hu : Cash U h' c')
    {d b : ℝ} (hh : h + 1 ≤ d) (hh' : h' + 1 ≤ d)
    (hc : max c c' + 100 ≤ b) : Cash (T + U) d b := by
  obtain ⟨P, r, hr, q, rfl⟩ := ht
  obtain ⟨P', r', hr', q', rfl⟩ := hu
  have a := hr.relabel (Q := P ⊕ P') Sum.inl
  have b' := hr'.relabel (Q := P ⊕ P') Sum.inr
  refine ⟨P ⊕ P', _, ⟨fun z => (a.tiny z).add (b'.tiny z) hh hh', fun x => ?_⟩, Sum.elim q q', ?_⟩
  · exact (((a.price x).add (b'.price x)).mono hc).congr fun _ => (map_add ..).symm
  · funext
    simp only [Function.comp_apply, map_add, Pi.add_apply, eval₂Hom_rename]
    rfl

/-- Cash in a passive resource. -/
theorem of_passive {F : I.Idx → ℂ} (hf : Passive L F h c) (ht : Res (C ∘ F) T) :
    Cash T (h + h) c := by
  obtain ⟨q, rfl⟩ := ht
  refine ⟨I.Param O, act X (C ∘ F), ⟨fun z => ?_, fun x => ?_⟩, q, ?_⟩
  · exact Tiny.sum hf.card fun i =>
      ((tiny_passive hf i).const.mul (tiny_kernel id i z)).mono (by simp)
  · apply hf.price.res
    refine ⟨x, funext fun _ => (map_act ..).trans ?_⟩
    simp [Function.comp_def]
  · funext z
    refine (map_act ..).trans ?_
    simp [Function.comp_def]

end Cash

/-! ## The harness lemma -/

variable {n τ : Type} [Fintype n] [DecidableEq n]

/--
Conditions to use the harness lemma. There is a bridge step on the
raw tensor `X` with a bit more room than required in boosting. If
we combine the output model with the passive `F` and a retired part
of controlled price, we get the right postcondition `next`. And,
when we trim the raw tensor, we get the price saving needed for
the multiplicity obstruction.
-/
structure Harness (p : Pace L) (ch : Chart n τ) (next : (O.Idx → Pol L) → Prop)
    (X : I.Idx → Pol L) (F : J.Idx → ℂ) (h c f d : ℝ) : Prop where
  hpos : 0 ≤ h
  room : 4 * h + 1 ≤ cap p
  cost : max c (d + f) + 100 ≤ O.gather - 1
  buffer : cap p ≤ Boost.height p
  passive : Passive L F h f
  size : Fits I h
  tiny (i) : Tiny (X i) h
  cut (t : Finset (Lane L)) (ht : t.card ≤ L^3) :
    ∃ Y : I.Idx → Pol L, (∀ i, Tiny (Y i) h) ∧
      (∀ i, Discard p t (X i - Y i)) ∧ (∀ x, Price L (eval x ∘ Y) d)
  rule (e : n ↪ Lane L) :
    ∃ model : τ → (I.Idx → Pol L) → Prop,
      Boost.Deform ch.views model (Boost.height p - cap p) (Boost.precision p + cap p)
        (wind e ch.high ∘ X) ∧
      ∀ t Z, model t Z →
        ∀ T, Cash T h c → ∀ U,
          Res (tmul (wind e (ch.low t)⁻¹ ∘ Z) (C ∘ F)) U → next (T + U)

namespace Harness

variable {ch : Chart n τ} {next : (O.Idx → Pol L) → Prop}
    {X : I.Idx → Pol L} {F : J.Idx → ℂ} {f d : ℝ}

section
variable (F) (g : (I.prod J).Param O → P) (r : O.Idx → MvPolynomial P ℂ)

/-- Linear part of the harness specialization. -/
private def weight (z : O.Idx) (i : I.Idx) : MvPolynomial P ℂ :=
  ∑ j, Local.kernel (MvPolynomial.X ∘ g) (pair i j) z * C (F j)

/-- The universal maker family. -/
private def dress (Y : I.Idx → Pol L) (z : O.Idx) : Parametric L P :=
  map C (r z) + ∑ i, map C (weight F g z i) * C (Y i)

/-- Harness operations, affine form. -/
private def useAt {S : Type} [CommRing S]
    (base : ℂ →+* S) (q : P → S) (Y : I.Idx → S) (z : O.Idx) : S :=
  eval₂Hom base q (r z) + ∑ i, eval₂Hom base q (weight F g z i) * Y i

/-- Local form. -/
private theorem use_eq {S : Type} [CommRing S]
    (base : ℂ →+* S) (q : P → S) (Y : I.Idx → S) :
    useAt F g r base q Y = (eval₂Hom base q ∘ r) + act (q ∘ g) (tmul Y (base ∘ F)) := by
  funext z
  rw [useAt, Pi.add_apply, Function.comp_apply, act, sum_pair]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_kernel, eval₂Hom_C, tmul_pair, Function.comp_apply,
    show eval₂Hom base q ∘ (MvPolynomial.X ∘ g) = q ∘ g from
      funext fun _ => eval₂Hom_X' ..]
  ac_rfl

private theorem eval_dress (Y : I.Idx → Pol L) (q) :
    eval q ∘ dress F g r Y = useAt F g r C q Y := by
  funext
  simp only [Function.comp_apply, dress, map_add, map_sum, map_mul, eval_map, eval_C]
  rfl

private theorem use_const {S : Type} [CommRing S]
    (base : ℂ →+* S) (q : P → ℂ) (Y : I.Idx → S) :
    useAt F g r base (base ∘ q) Y = fun z =>
      base (eval q (r z)) + ∑ i, base (eval q (weight F g z i)) * Y i := by
  funext
  simp only [map_eval, eval_map]
  rfl

omit [DecidableEq n] in
private theorem wind_use (e : n ↪ Lane L) (m : Matrix n n ℂ) (q : P → ℂ)
    (Y : I.Idx → Pol L) :
    wind e m ∘ useAt F g r C (C ∘ q) Y = useAt F g r C (C ∘ q) (wind e m ∘ Y) := by
  rw [use_const, use_const]
  funext
  simp only [wind, Function.comp_apply, map_add, map_sum, map_mul, pump_C]

private theorem eval_use (x : Vars L → ℂ) (q : P → ℂ)
    (Y : I.Idx → Pol L) :
    eval x ∘ useAt F g r C (C ∘ q) Y = useAt F g r (RingHom.id ℂ) q (eval x ∘ Y) := by
  rw [use_const]
  funext
  simp only [Function.comp_apply, map_add, map_sum, map_mul, eval_C]
  rfl

end

variable (g : (I.prod J).Param O → P) (r : O.Idx → MvPolynomial P ℂ)
    (hs : Harness p ch next X F h c f d) (hr : Pot L r h c)
include hs

private theorem tiny_weight (z i) : Tiny (weight F g z i) (h+h) :=
  Tiny.sum hs.passive.card fun j =>
    (tiny_kernel ..).mul_free (tiny_passive hs.passive j).const

include hr

private theorem tiny_dress {Y : I.Idx → Pol L} (ht : ∀ i, Tiny (Y i) h) (z) :
    Tiny (dress F g r Y z) (cap p) := by
  refine (hr.tiny z).map_C.add (Tiny.sum hs.size fun i =>
    (tiny_weight g hs z i).map_C.mul (ht i).const) ?_ ?_
  all_goals linarith only [hs.room, hs.hpos]

private theorem cheap_dress {Y : I.Idx → Pol L} (hp : ∀ x, Price L (eval x ∘ Y) d)
    (q : P → ℂ) (x : Vars L → ℂ) :
    Price L (eval x ∘ (eval (C ∘ q) ∘ dress F g r Y)) (O.gather - 1) := by
  rw [eval_dress, eval_use, use_eq]
  exact ((hr.price q).add (((hp x).prod hs.passive.price).res ⟨_,rfl⟩)).mono hs.cost

private theorem deform (e : n ↪ Lane L) (q : P → qbar) (hq : ∀ a, IsOfFinOrder (q a)) :
    Boost.Deform ch.views (fun t Z => next (wind e (ch.low t)⁻¹ ∘ Z))
      (Boost.height p) (Boost.precision p)
      (wind e ch.high ∘
        (eval (C ∘ (algebraMap qbar ℂ ∘ q)) ∘ dress F g r X)) := by
  rw [eval_dress, wind_use]
  obtain ⟨model, bridge, post⟩ := hs.rule e
  choose a hai hae hab using fun z i => (tiny_weight g hs z i).roots hq
  choose b hbi hbe hbb using fun z => (hr.tiny z).roots hq
  have eu (σ : qbar →+* ℂ) (Y : I.Idx → Pol L) :
      useAt F g r C (C ∘ (σ ∘ q)) Y =
        fun z => C (σ (b z)) + ∑ i, C (σ (a z i)) * Y i := by
    rw [use_const]
    simp only [hae, hbe]
  rw [eu]
  rw [← sub_add_cancel (Boost.height p) (cap p), ← add_sub_cancel_right (Boost.precision p) (cap p)]
  refine bridge.affine a b (sub_nonneg.mpr hs.buffer) (cap_nonneg p) hai hbi ?_ ?_
  · intro σ z
    refine le_trans ?_ (Real.exp_le_exp.mpr hs.room)
    rw [Real.exp_add]
    have he : 2 ≤ exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    rw [mul_two]
    refine add_le_add ((hbb z σ).trans (Real.exp_le_exp.mpr ?_))
      ((Finset.sum_le_sum fun i _ => hab z i σ).trans ?_)
    · linarith only [hs.hpos]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hs.size (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hs.hpos]
  · intro σ t _ Z hZ
    rw [← eu, wind_use, use_eq]
    exact post t Z hZ _ ⟨_, r, hr, _, rfl⟩ _ ⟨_, rfl⟩

private theorem maker : Maker p ch next (dress F g r X) where
  tiny := tiny_dress g r hs hr hs.tiny
  deform := deform g r hs hr
  trim t ht := by
    obtain ⟨Y, hY, hd, hp⟩ := hs.cut t ht
    refine ⟨_, ⟨tiny_dress g r hs hr hY, cheap_dress g r hs hr hp⟩, fun q z => ?_⟩
    change Discard p t ((eval (C ∘ q) ∘ dress F g r X) z - (eval (C ∘ q) ∘ dress F g r Y) z)
    rw [eval_dress, eval_dress, useAt, useAt, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine High.sum fun i _ => ?_
    rw [← mul_sub]
    exact (hd i).any_mul _

omit hr

/-- Combining passive spectator, restrictions and cash with this
bridge gives the specialization and deformation conditions of a maker. -/
theorem makes {T U : O.Idx → Pol L} (ht : Cash T h c) (hu : Res (tmul X (C ∘ F)) U) :
    Makes p ch next (T + U) := by
  obtain ⟨P, r, hr, q, rfl⟩ := ht
  obtain ⟨m, rfl⟩ := hu
  intro G
  refine ⟨P ⊕ (I.prod J).Param O ⊕ O.Idx, _,
    fun z => MvPolynomial.X (.inr (.inr z)), Sum.elim q (Sum.elim m G), ?_, ?_,
    maker (Sum.inr ∘ Sum.inl) _ hs (hr.relabel Sum.inl),
    fun _ => (Tiny.var _).mono (cap_nonneg _)⟩
  · rw [eval_dress, use_eq]
    congr 1
    funext
    simp only [Function.comp_apply, eval₂Hom_rename]
    rfl
  · funext; simp

end Harness

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
