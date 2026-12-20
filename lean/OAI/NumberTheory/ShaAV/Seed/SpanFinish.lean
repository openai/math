module
public import OAI.NumberTheory.ShaAV.Seed.SpanSparse
public import OAI.NumberTheory.ShaAV.Seed.SpanIndex
import OAI.NumberTheory.ShaAV.Seed.SpanMove
import OAI.NumberTheory.ShaAV.AG.CI.BaseFree
import OAI.NumberTheory.ShaAV.Seed.SecBasic

/-!
# Finishing the spanning lemma

A basepoint-free space generates the entire section space already in
degree bounded by a constant times its degree. For us it costs little
extra to multiply by the needed sections, thanks to the plain supply
of cheap sections. Thus the moving argument bootstraps a single tight
section to a full supply of tight sections.

This file puts everything together for the spanning lemma, leaving
the Hilbert growth input as a hypothesis.
-/

public section

namespace SAV.Span.Config

open OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module

variable [NNData] [MetricKit] {X : AV} [X.Standard] [X.Algebraic] {F : Amb} {hF : X.Defined F}

private lemma mul (c : Config hF) {j k : ℕ} {A B H : ℝ}
    (hs : Submodule.span ℂ {f | X.SmallSec 1 j X.act c.K A f} = X.sec 1 j)
    (hle : A + B ≤ H) :
    X.sec 1 j * c.tightSpan k B ≤ c.tightSpan (j+k) H := by
  rw [← hs, tightSpan, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨f,hf,g,hg,rfl⟩
  change X.SmallSec _ _ _ _ _ f at hf
  refine ⟨(hf.mul hg.1).mono hle, fun e x hx => ?_⟩
  rw [X.fee_mul]
  exact (mul_le_mul (hf.fin ..) (hg.2 e x hx) (X.fee_nonneg ..) zero_le_one).trans_eq
    (one_mul _)

variable [PlainAPI]

private lemma boost (hF : X.Defined F) :
    ∃ r : ℕ, 0 < r ∧ ∃ P : ℝ, ∀ (c : Config hF) {d : ℕ} {B H : ℝ},
      0 < d → r*d ≤ c.L → B + P * c.L ≤ H →
      (∀ x : X, ∃ f ∈ c.tightSpan d B, f x ≠ 0) →
      c.tightSpan c.L H = X.sec 1 c.L := by
  obtain ⟨r,hr,gen⟩ := X.exists_baseFree
  obtain ⟨P,hP,plain⟩ := PlainAPI.plain X
  refine ⟨r,hr,P,?_⟩
  intro c d B H hd hL hB hz
  apply le_antisymm (c.tightSpan_le ..)
  rw [X.sec_one]
  choose f hf hfne using hz
  have hmem x : f x ∈ X.forms d := by rw [← X.sec_one]; exact c.tightSpan_le _ _ (hf x)
  apply (gen hd hL hmem (fun x => ⟨x,hfne x⟩)).trans
  refine Submodule.span_le.mpr ?_
  have cost : P * ((c.L - d : ℕ) : ℝ) + B ≤ H := by
    apply le_trans _ hB
    rw [add_comm]
    gcongr
    exact Nat.sub_le ..
  have hm := mul c (k := d) (plain _ c.hK _) cost
  rw [X.sec_one, Nat.sub_add_cancel ((Nat.le_mul_of_pos_left _ hr).trans hL)] at hm
  rintro _ ⟨x,q,hq,rfl⟩
  exact hm (Submodule.mul_mem_mul hq (hf x))

omit [NNData] [MetricKit] [PlainAPI] in
private lemma degree {L r : ℕ} (hr : 0 < r) (hL : 2*r ≤ L) :
    ∃ d : ℕ, 0 < d ∧ r*(2*d) ≤ L ∧ L ≤ (4*r)*d := by
  let d := L / (2*r)
  have hr2 : 0 < 2*r := by positivity
  have hd : 0 < d := Nat.div_pos hL hr2
  refine ⟨d,hd,?_,?_⟩
  · rw [← mul_assoc, mul_comm r 2]
    exact Nat.mul_div_le ..
  · calc
      L ≤ (2*r)*(d+1) := (Nat.lt_mul_div_succ L hr2).le
      _ ≤ (2*r)*(2*d) := Nat.mul_le_mul_left _ (by omega)
      _ = (4*r)*d := by ring

lemma finish [Mark.Lifting] [TorusKit] [Pads] [IndexTheory]
    [X.Simple] [NumberField F] (hF : X.Defined F)
    {E : ℝ} (hE : 0 < E)
    (growth : ∀ d : ℕ, 0 < d →
      (d:ℝ)^X.g ≤ E * finrank ℂ (X.forms d) ∧
      (finrank ℂ (X.forms d) : ℝ) ≤ E * (d:ℝ)^X.g) :
    ∃ C₀ : ℕ, ∀ (c : Config hF) {C : ℕ}, C₀ ≤ C → C ≤ c.p.val → C ≤ c.L →
      c.T.Hard (c.threshold C) →
      c.tightSpan c.L ((C : ℝ) * c.L) = X.sec 1 c.L := by
  obtain ⟨r,hr,P,boost⟩ := boost hF
  obtain ⟨B,_,n,start⟩ := sparse hF hE growth (4*r)
  obtain ⟨I,free⟩ := base_free hF
  obtain ⟨R,_,mv⟩ := move hF
  refine ⟨⌈B + R + P⌉₊ + I + n + 2*r, ?_⟩
  intro c C hC hp hL hard
  obtain ⟨d,hd,hrd,hLd⟩ := degree hr (L := c.L) (by omega)
  have hd2 : 2*d ≤ c.L := (Nat.le_mul_of_pos_left _ hr).trans hrd
  have hdL : d ≤ c.L := by omega
  obtain ⟨f,ne,hf⟩ := start c (by omega) hd hdL hLd
  refine boost c (B := B*c.L + R*c.L) (by omega) hrd ?_ ?_
  · rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (Nat.ceil_le.mp (by omega)) (by positivity)
  · exact free c (by omega) hard hd2 ne
      (by rw [← X.sec_one]; exact c.tightSpan_le ..) (mv c hdL hf)

end SAV.Span.Config
