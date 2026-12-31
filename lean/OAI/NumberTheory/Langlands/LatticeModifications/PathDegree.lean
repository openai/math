module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.TerminalDegree
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Bounded

/-!
# Residual degree along a path
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

lemma Step.Modifies.shift_degreeAt {n p : ℕ} [Fact p.Prime] {E K : Type}
    [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
    {s : Step n E} {t : Tag p K} {x y : Coset n E (WittVector p (unitBall K)) (Frame p K)}
    (h : s.Modifies t.z x y) (e : E) :
    y.red.degreeAt e = x.red.degreeAt e +
      Residual.degree ((s.diag (Laurent.pu p (resField K))) e) := by
  obtain ⟨g,rfl,rfl⟩ := h
  rw [Coset.red_mk,Coset.red_mk,map_mul,Step.map_diag,t.red_z,Coset.degreeAt_mk]
  exact Residual.degree_mul _ _

namespace Wall

open AlgebraicGeometry.Langlands

section

variable {n : ℕ} {E : Type} {G : Ground} {F : FieldOver G} {Q Q' : Osc F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

namespace Dock

lemma range [MatchAPI] [Finite E] (d : Dock n E (F.perf A))
    (x : (A →ₐ[F.K] F.K) → Coset n E F.W F.Frame)
    (h : ∀ z, Coset.toMer (x z) = (d.map (F.eval z)).start) :
    (∃ m, ∀ z, (x z).Bounded m) ∧ ∀ e, ∃ f : Berk A → ℤ,
      Continuous f ∧ ∀ z, f (Berk.pt z) = (x z).red.degreeAt e := by
  choose y hy leg using fun z => (d.map (F.eval z)).onshore
  have xy : x = fun z => y z 0 :=
    funext fun z => Coset.toMer_injective ((h z).trans (hy z 0))
  suffices ∀ i : Fin (d.len + 1), (∃ m, ∀ z, (y z i).Bounded m) ∧ ∀ e, ∃ f : Berk A → ℤ,
      Continuous f ∧ ∀ z, f (Berk.pt z) = (y z i).red.degreeAt e from xy.symm ▸ this 0
  intro i
  induction i using Fin.reverseInduction with
  | last =>
    obtain ⟨g,hg⟩ := (Gauge.mf_pole_zero_iff _).mp d.last
    have eq (z) : y z (Fin.last d.len) = Coset.mk F.W (Gauge.map (terminalEval G.p z) g) := by
      apply Coset.toMer_injective
      erw [← hy,Coset.toMer_mk]
      congr 1
      change Gauge.map _ (d.tail (Fin.last d.len)) = _
      rw [← hg]; ext
      exact MF.map_of ..
    simp_rw [eq]
    exact ⟨g.bounded_terminal,g.continuous_degreeAt⟩
  | cast i ih =>
    have hm (z) : (d.step i).rev.Modifies (d.tag i).z (y z i.succ) (y z i.castSucc) := by
      have h : (d.step i).Modifies (d.tag i).z (y z i.castSucc) (y z i.succ) := (leg z i).1
      obtain ⟨f,hf,hf'⟩ := h
      exact ⟨_,hf',by rw [Step.diag_rev,mul_inv_cancel_right]; exact hf⟩
    obtain ⟨⟨m,hb⟩,he⟩ := ih
    refine ⟨⟨m+1,fun z => Step.Modifies.bounded (hm z) (hb z)⟩,fun e => ?_⟩
    obtain ⟨f,hc,hf⟩ := he e
    refine ⟨fun b => f b +
      Residual.degree ((d.step i).rev.diag (Laurent.pu G.p (resField F.K)) e),
      hc.add continuous_const,fun z => ?_⟩
    rw [(hm z).shift_degreeAt,← hf]

end Dock
end

namespace Scene.Path

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  [MatchAPI] {x : C.Path A} {b : ℝ} {N : ℕ}

lemma bounded (h : x.Harbor b N) : ∃ m, ∀ z, C.Bounded (x.strings z) m := by
  choose d hd _ using fun i => h.dock i
  choose a ha using fun i => ((d i).range _ (fun z =>
    (x.end_mer z i).trans ((hd i).map (F.eval z)).symm)).1
  obtain ⟨m,hm⟩ := (Set.finite_range a).bddAbove
  exact ⟨m,fun z i => (ha i z).weaken (hm (Set.mem_range_self _))⟩

lemma continuous_degreeAt (h : x.Harbor b N) (i : R.I) (e : R.E) :
    ∃ f : Berk A → ℤ, Continuous f ∧ ∀ z, f (Berk.pt z) =
      ((x.strings z i).lat (Fin.last _)).red.degreeAt e := by
  obtain ⟨d,hd,-⟩ := h.dock i
  exact (d.range _ (fun z => (x.end_mer z i).trans (hd.map (F.eval z)).symm)).2 e

lemma continuous_redDegree (h : x.Harbor b N) (i : R.I) :
    ∃ f : Berk A → ℤ, Continuous f ∧ ∀ z, f (Berk.pt z) = (x.strings z i).redDegree := by
  choose d hc hd using continuous_degreeAt h i
  let := Fintype.ofFinite R.E
  refine ⟨fun b => ∑ e, d e b,continuous_finsetSum _ (fun e _ => hc e),fun z => ?_⟩
  rw [Tags.String.redDegree,Coset.redDegree,finsum_eq_sum_of_fintype]
  simp_rw [hd]

end Scene.Path
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
