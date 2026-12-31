module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sprinkles
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air

/-!
# Nearly filling a garland

Choose rational exposure vertices spanning the full exposure.
We can launch immediately short of the full width with rational
blending and strict room at any sufficiently small margin,
around a nominal launch scaled by 1−2*margin.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland

open Filter Topology Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type} [Fintype ι]
    (G : Garland a ss ι) (p : Nat.Primes)

set_option backward.isDefEq.respectTransparency.types false in
structure Blend (χ : Option G.marks.Atom → G.marks.Atom → ℝ) (y : G.Socket → ℝ)
    (m : Option G.marks.Atom → ℝ) : Prop where
  cash : Exact m
  pos (i) : 0 < m i
  total : ∑ i, m i = 1
  blend : ∑ i, m i • χ i = G.hope p y

structure Simplex (χ : Option G.marks.Atom → G.marks.Atom → ℝ) (x : G.Socket → ℝ) :
    Prop where
  positive (i j) : 0 < χ i j
  cash (i) : Exact (χ i)
  surrounds :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ᶠ y in 𝓝 ((1-2*d) • x),
      (∀ k, y k ∈ Set.Icc ((1-3*d) * x k) ((1-d) * x k)) ∧
      ∃ m, G.Blend p χ y m


variable {G p} {x : G.Socket → ℝ}

lemma Good.simplex (hg : G.Good p) (hx : ∀ k, 0 < x k) : ∃ χ, G.Simplex p χ x := by
  have h : ∀ᶠ z in 𝓝 (G.hope p x), ∀ i, 0 < z i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (hg.hope_pos hx i))
  obtain ⟨χ,hpos,hcash,hm⟩ := simplex_mem h
  refine ⟨χ,hpos,hcash,?_⟩
  have run : Tendsto (fun d : ℝ => (1-2*d) • x) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun d : ℝ => (1-2*d) • x) by fun_prop).continuousAt
      (x := 0)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, run.eventually (eventually_eventually_nhds.mpr
    ((G.hope p).continuous_of_finiteDimensional.continuousAt.eventually hm))] with d hd hl
  have box : ∀ᶠ y in 𝓝 ((1-2*d) • x), ∀ k, y k ∈ Set.Icc ((1-3*d)*x k) ((1-d)*x k) :=
    eventually_all.mpr fun k => (continuous_apply k).continuousAt.eventually <|
      Icc_mem_nhds
        (mul_lt_mul_of_pos_right (by linarith [show 0 < d from hd]) (hx k))
        (mul_lt_mul_of_pos_right (by linarith [show 0 < d from hd]) (hx k))
  intro hn
  obtain ⟨U,hU,o,ne⟩ := mem_nhds_iff.mp ((box.and hl).and hn)
  obtain ⟨y,hy,c⟩ := hg.tune o ⟨_,ne⟩
  obtain ⟨⟨lo,ok⟩,n⟩ := hU hy
  obtain ⟨m,p,e,l,h⟩ := ok c
  exact n ⟨lo,m,e,p,l,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland

