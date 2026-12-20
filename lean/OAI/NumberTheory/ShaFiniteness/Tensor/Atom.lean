module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Center
public import OAI.NumberTheory.ShaFiniteness.Tensor.Match

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Test

variable {s : Site w B} {t : Bool → Site w B} {e : ℕ ↪ ℕ}

lemma main_surplus {c d : V → Chamber} (good : Good s c)
    (hd : ∀ v, (d v).On (Set.range e)ᶜ)
    {H} {f : Comparison s t (s.atom d) H} (hf : f.Main e d) :
    0 ≤ f.surplus e c := by
  apply le_trans _ (hf.lower c)
  have : pair (s.atom d) (s.atom (readdr e c)) = 0 := (good e d hd).1
  rw [this, neg_zero]

lemma aux_surplus {c : V → Chamber} (good : Good s c)
    {y : s.X} (hy : s.Term (Set.range e)ᶜ y)
    (zero : pair y (s.atom (readdr e c)) = 0)
    {H} {f : Comparison s t (s.aux y) H} (hf : f.Auxiliary e y) :
    0 ≤ f.surplus e c := by
  apply le_trans _ (hf.lower c)
  rw [zero]
  refine sub_nonneg.mpr (good.center e _ (fun g hg => ?_))
  rw [← s.aux_act, hy.fixed hg disjoint_compl_right]

namespace Optimal
variable (opt : Optimal score s)
include opt

private lemma infinitesimal (q : Query V)
    (ih : ∀ r, (atom r).code < (atom q).code → Good s (question r))
    (d : V → Chamber) (hd : ∀ v, (d v).On (Set.range e)ᶜ) :
    pair (s.atom d) (s.atom (readdr e (question q))) ≤ 0 := by
  let y := s.atom d
  let x := s.atom (readdr e (question q))
  have bound (a : ℝ) (ha : 0 < a) : pair y x ≤ a * (size y ^ 2 / 2) := by
    have hy : s.Term (Set.range e)ᶜ (dil a y) := (Site.Term.atom d hd).dil _
    obtain ⟨_, down, f, hf⟩ := opt.auxiliary e _ hy 0
    have E := energy_bound f e down q (by
      intro r h
      refine aux_surplus (ih r h) hy ?_ hf
      have zero : pair y (s.atom (readdr e (question r))) = 0 := (ih r h e d hd).1
      rw [pair_dil_left ha.le, zero, mul_zero])
    apply le_of_mul_le_mul_left _ ha
    rw [← pair_dil_left ha.le]
    apply le_trans (f.auxiliary_estimate hf E)
    apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (size_nonneg _) (s.aux_size _) 2)
      (by norm_num))
    rw [size_dil ha.le]
    exact le_of_eq (by ring)
  have lim : Tendsto (fun a => a * (size y ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.mul_const (size y ^ 2 / 2)
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

lemma atom_good (q : Query V) : Good s (question q) := by
  induction q using (measure (fun r : Query V => (atom r).code)).wf.induction with
  | h q ih =>
    intro e d hd
    let c := readdr e (question q)
    let x := s.atom c
    let y := s.atom d
    let z := s.price (fun v => cadd (s.meter.eval (c v)) (s.meter.eval (d v)))
    obtain ⟨_, down, f, hf⟩ := opt.main e d hd 0
    have E := energy_bound f e down q (fun r h => main_surplus (ih r h) hd hf)
    have zero : pair y x = 0 := (opt.infinitesimal q ih d hd).antisymm
      (neg_nonpos.mp ((hf.lower _).trans (f.surplus_nonpos E)))
    have energy : size z ^ 2 ≤ size x ^ 2 + size y ^ 2 :=
      (hf.energy _).trans (add_le_add E le_rfl)
    have hc : ∀ v, (c v).On (Set.range e) := fun _ => Chamber.rename_range ..
    have px : size x ^ 2 ≤ pair z x := s.price_inc disjoint_compl_right c d hc hd
    have py : size y ^ 2 ≤ pair z y := by
      rw [show z = s.price (fun v => cadd (s.meter.eval (d v)) (s.meter.eval (c v))) from
        congrArg s.price (funext fun v => cadd_comm ..)]
      exact s.price_inc disjoint_compl_left d c hd hc
    change pair y x = 0 ∧ z = cadd x y
    refine ⟨zero, eq_cadd ?_⟩
    rw [pair_comm x y, pair_comm x z, pair_comm y z]
    linarith only [zero, energy, px, py]

end Optimal
end OAI.NumberTheory.ShaFiniteness.Tensor
