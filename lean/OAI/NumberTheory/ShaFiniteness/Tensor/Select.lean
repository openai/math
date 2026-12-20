module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Slice
public import OAI.NumberTheory.ShaFiniteness.Tensor.Selection

/-!
# Building blocks and concluding selection

Cuts whose indicator flags are approximated by terms on A form
a closed sublattice, hence a complete sublattice. Independence
across disjoint A, D follows immediately by continuity in the
factorization result. The resulting block system includes the
required flags since cuts can be recovered with clipped ramps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Optimal

variable (s : Site w B)

def field (A : Set ℕ) := closure {x | s.Term A x}

def lattice (A : Set ℕ) : CompleteSublattice (Obj s.X) := by
  refine .ofClosed {c | ind c ∈ field s A} ?_ ?_ ?_ ?_
    (isClosed_closure.preimage continuous_ind)
  · rw [Set.mem_ofPred, ind_bot]
    exact subset_closure (show s.Term A 0 from .zero)
  · rw [Set.mem_ofPred, ind_top]
    exact subset_closure (show s.Term A _ from .shift .zero _)
  · intro c d hc hd
    rw [Set.mem_ofPred, ind_sup]
    exact map_mem_closure₂ continuous_sup hc hd (fun _ h _ k => Site.Term.sup h k)
  · intro c d hc hd
    rw [Set.mem_ofPred, ind_inf]
    exact map_mem_closure₂ continuous_inf hc hd (fun _ h _ k => Site.Term.inf h k)

variable {s} {A D : Set ℕ}

lemma lives {x} (hx : s.Term A x) : Lives (lattice s A) x :=
  fun t => isClosed_closure.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    subset_closure (show s.Term A _ from
      (((hx.dil _).shift _).inf (.shift .zero _)).sup (.shift .zero _)))

lemma chamber {x} (hx : s.meter.Ch A x) : Lives (lattice s A) x := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← s.law.diag]
  exact lives (.atom (fun _ => z) (fun _ => hz))

variable (opt : Optimal score s)
include opt

lemma field_pair (h : Disjoint A D) {x y}
    (hx : x ∈ field s A) (hy : y ∈ field s D) :
    pair x y = len x * len y := by
  have extend (z : s.X) (hz : s.Term A z) : pair z y = len z * len y := by
    have cl : IsClosed {w | pair z w = len z * len w} := isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun _ hw => opt.term_pair h hz hw) cl hy
  have cl : IsClosed {z | pair z y = len z * len y} := isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (fun _ => extend _) cl hx

def block (opt : Optimal score s) : BlockSystem (Obj s.X) where
  total_eq := s.total_one
  lattice := lattice s
  mono _ _ le _ hx := closure_mono (fun _ h => Site.Term.mono h le) hx
  indep h _ _ hx hy := by
    rw [← pair_ind, ← len_ind, ← len_ind]
    exact opt.field_pair h hx hy

def pre (opt : Optimal score s) : Pre s where
  block := opt.block
  ch_on := chamber
  price_on {_} {x} hx := by
    choose c hc eq using hx
    rw [← show s.meter.eval ∘ c = x from funext eq]
    exact lives (.atom c hc)
  price_add := opt.price_add
  tensor := by
    intro A D h x x' y y' hx hx' hy hy'
    exact opt.block.dist_sq_add h
      (chamber (s.meter.ch_eval hx)) (chamber (s.meter.ch_eval hy))
      (chamber (s.meter.ch_eval hx')) (chamber (s.meter.ch_eval hy')) (by simp)

end Optimal

lemma select {M : Type*} {s : M → Site w B} (space : Space s) : Selection s := by
  intro g fee init
  obtain ⟨m, opt, often⟩ := exists_optimal space fee init score (fun f => score_transfer f)
  exact ⟨m, ⟨opt.pre⟩, often⟩

end OAI.NumberTheory.ShaFiniteness.Tensor
