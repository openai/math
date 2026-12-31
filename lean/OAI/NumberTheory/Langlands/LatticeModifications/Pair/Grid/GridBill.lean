module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Sensor accounting on a positive grid
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid

open scoped Ac

variable {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}} [Abel E]
variable {G : Grid s C E} {A X Y Z L : C.ac} {f : Mor X Y} {q : Mor Y L}

public lemma Good.coker_iso (h : G.Good) (hc : G.Coker f q) {r : Mor Y Z}
    (hr : G.Coker f r) : ∃ e : IsoA L Z, q ≫ₐ e.hom = r :=
  h.epi_iso hc.toEpi hr.toEpi (fun i => (hc.exact i).range.symm.trans (hr.exact i).range)

public lemma Coker.pre_epi (hc : G.Coker f q) {a : Mor A X} (ha : G.Epi a) :
    G.Coker (a ≫ₐ f) q :=
  ⟨hc.toEpi, ha.source, fun i => by
    rw [AF.map_seq]
    exact ExactA.iff_range.mpr (by
      rw [Mor.range_seq,(ha.epic i).range,Mor.push_top,(hc.exact i).range])⟩

public lemma Good.sensor (h : G.Good) {a : Mor A X}
    (hf : G.Epi f) (hc : G.Coker (a ≫ₐ f) q)
    (z : Mor X Z) (hz : G.Pos Z)
    (ker : ∀ i, ((G.eval i).map f).ker = ((G.eval i).map z).ker) :
    ∃ L₁ L₂ : C.ac, ∃ q₁ : Mor Z L₁, ∃ q₂ : Mor Z L₂,
      G.Coker z q₁ ∧ G.Coker (a ≫ₐ z) q₂ ∧
      C.ext (C.unpack Y) (C.unpack Z) (C.unpack L₁) ∧
      ∃ I : C.ac, C.ext (C.unpack I) (C.unpack Y) (C.unpack L) ∧
        C.ext (C.unpack I) (C.unpack Z) (C.unpack L₂) := by
  obtain ⟨I,p,k,hp,hk,pk,t⟩ := h.image hc
  obtain ⟨j,rfl⟩ := h.descend hf hz z (fun i => (ker i).le)
  have hj : G.Mono j := by
    refine ⟨hf.target,hz,fun i => Mor.monic_iff_ker.mpr ?_⟩
    apply (hf.epic i).pull_injective
    rw [← Mor.ker_seq, ← AF.map_seq,Mor.pull_bot,ker]
  obtain ⟨L₁,q₁,t₁,h₁⟩ := h.quotient hj
  obtain ⟨L₂,q₂,t₂,h₂⟩ := h.quotient (hk.seq hj)
  refine ⟨_,_,q₁,q₂,(h.coker t₁ hj.source h₁.target).pre_epi hf,?_,t₁.ext,I,t.ext,t₂.ext⟩
  rw [← Mor.seq_assoc,← pk,Mor.seq_assoc]
  exact (h.coker t₂ hk.source h₂.target).pre_epi hp

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid
