module

import OAI.NumberTheory.ShaFiniteness.Flags.LayeredEq
public import OAI.NumberTheory.ShaFiniteness.Tensor.Atom
public import OAI.NumberTheory.ShaFiniteness.Tensor.ApproxTest
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra

/-!
# Twist and slice

With the richer terms, matching traces in each component suffices:
if a comparison matches tests at all slicing thresholds of the
twisting price, then that price pairs independently with every
surviving term.

First use this with main twists, deducing independence of atom
vs. term. This allows the same argument with auxiliary twists by
terms; passing to infinity now gives independence of term vs. term.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Optimal

open Set hiding pair_comm

variable {s : Site w B} {A D : Set ℕ}

lemma slice {e : ℕ ↪ ℕ} (l : s.X)
    (twist : ∀ r, ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), ∀ q, 0 ≤ f.surplus e (question q))
    {x : s.X} (hx : x ∈ closure (range (Test.eval s e))) :
    pair l x = len l * len x := by
  apply pair_eq_prod s.normalized
  intro r
  obtain ⟨_, down, f, nn⟩ := twist r
  have closed : IsClosed {z : s.X | pair (ind (cut l r)) z = len (cut l r) * len z} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (range_subset_iff.mpr (conditional_test f e down nn)) closed hx

variable (opt : Optimal score s)
include opt

lemma atom_term (h : Disjoint A D) {x : s.X} (hx : s.Term A x)
    {d : V → Chamber} (hd : ∀ v, (d v).On D) : pair x (s.atom d) = 0 := by
  obtain ⟨_, af, ha, hx'⟩ := hx.finite
  obtain ⟨_, df, hD, hd'⟩ := chamber_finite hd
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.mono ha hD)
  have outside := fun v => (hd' v).mono avoid
  have fact := slice (s.atom d) (fun r => by
      obtain ⟨_, down, f, hf⟩ := opt.main e d outside r
      exact ⟨_, down, f, fun q => main_surplus (opt.atom_good q) outside hf⟩)
    (term_approx s he hx')
  rw [pair_comm, fact, s.len_atom, zero_mul]

lemma aux_term (h : Disjoint D A) {x y : s.X} (hy : s.Term D y) (hx : s.Term A x) :
    pair (s.aux y) x = len (s.aux y) * len x := by
  obtain ⟨_, af, ha, hx'⟩ := hx.finite
  obtain ⟨_, df, hd, hy'⟩ := hy.finite
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.symm.mono ha hd)
  have outside := hy'.mono avoid
  refine slice (s.aux y) ?_ (term_approx s he hx')
  intro r
  obtain ⟨_, down, f, hf⟩ := opt.auxiliary e y outside r
  exact ⟨_, down, f, fun q => aux_surplus (opt.atom_good q) outside
    (opt.atom_term disjoint_compl_left outside (fun _ => Chamber.rename_range ..)) hf⟩

lemma term_pair (h : Disjoint A D) {x y : s.X} (hx : s.Term A x) (hy : s.Term D y) :
    pair x y = len x * len y := by
  have closed : IsClosed {z | pair z y = len z * len y} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  apply closed.mem_of_tendsto (s.aux_asymptote x)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hi := inv_nonneg.mpr ht
  rw [pair_dil_left hi, len_dil hi, opt.aux_term h (hx.dil t) hy, mul_assoc]

lemma price_add (h : Disjoint A D) {x y : V → s.X}
    (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y) := by
  choose c hc ex using hx
  choose d hd ey using hy
  obtain ⟨_, af, ha, hc'⟩ := chamber_finite hc
  obtain ⟨_, df, hD, hd'⟩ := chamber_finite hd
  obtain ⟨e, he, avoid⟩ := embedding_fix af df (h.mono ha hD)
  obtain ⟨q, lim⟩ := fixed_samples s he c hc'
  rw [← show s.meter.eval ∘ d = y from funext ey, ← show s.meter.eval ∘ c = x from funext ex]
  let Y := s.meter.eval ∘ d
  have pc := s.price_continuous
  have closed : IsClosed {X : V → s.X |
      s.price (fun v => cadd (X v) (Y v)) = cadd (s.price X) (s.price Y)} :=
    isClosed_eq (pc.comp (by fun_prop)) (by fun_prop)
  exact closed.mem_of_tendsto lim (.of_forall fun n =>
    (opt.atom_good (q n) e d (fun v => (hd' v).mono avoid)).2)

end Optimal
end OAI.NumberTheory.ShaFiniteness.Tensor
