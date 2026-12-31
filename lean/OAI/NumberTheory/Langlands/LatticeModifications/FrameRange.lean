module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesWindow
public import OAI.NumberTheory.Langlands.AG.GoodBounds
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
import OAI.NumberTheory.Langlands.LatticeModifications.Fix.InputJet
import OAI.NumberTheory.Langlands.LatticeModifications.MatricesSwing
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull

/-! # Framing chains and pairs -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space


variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]
section
variable [BM (Space k)]

class Framing : Prop where
  unit : Framed (𝟙 (latSpace p k n E)) 0
  chain (u : List (Step n E)) : Framed (chain.src p k u) (wordDim u)
  pair (u v : List (Step n E)) :
    Framed (pair.fst p k u v ≫ _root_.OAI.NumberTheory.Langlands.LatticeModifications.chain.src ..) (wordDim u + (wordDim v : ℤ))

variable {p k n E}
lemma Framed.split {Y : Space k} {f : Y ⟶ latSpace p k n E} {b} (hf : Framed f b) :
    Framed (pb.snd f (Fix.input ..)) b :=
  ⟨hf.rep.base (pb.isPullback ..),hf.bound.base (pb.isPullback ..), fun l =>
    let ⟨_,h,⟨a⟩⟩ := hf.action l
    ⟨_,h,⟨a.pull (Fix.inputGD ..)⟩⟩⟩
end

variable [ChowBM k] [Biv (Space k)] [CycleAPI k]
  [Good (pt k)] [RatBoundAPI k] [ChowPointAPI k] [OpDetectAPI k]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E] [PairProper p k n E]


lemma framing : Framing p k n E := by
  have chain' (u : List (Step n E)) : Framed (chain.src p k u) (wordDim u) := by
    have h := chain.orient_strong p k u
    refine ⟨h.rep, by simpa only [neg_neg] using h.rel, fun l =>
      ⟨l + (u.length + u.length),by omega,⟨chain.jetAction p k ?_⟩⟩⟩
    unfold JetReaches; norm_cast; omega
  refine ⟨⟨.id _, (BProper.id _).rel_mono,
    fun l => ⟨l,le_rfl,⟨.trivial _⟩⟩⟩, chain', fun u v => ?_⟩
  have hf := pair.fst_proper p k u v
  refine ⟨hf.rep.comp (chain' u).rep, .precomp (chain' u).rep (chain' u).bound ?_, fun l =>
    ⟨l+2*u.length+2*v.length, by omega,⟨pair.jetAction p k
      (by unfold JetReaches; norm_cast; omega) (by unfold JetReaches; norm_cast; omega)⟩⟩⟩
  obtain ⟨_,a,b,s⟩ := obtain_pb (chain.src p k u) (chain.src p k v)
  obtain ⟨i,e,g⟩ := s.exists_lift _ _ pair.condition_src
  have : Mono i := ⟨fun _ _ h => pair.hom_ext
    (by rw [← e, ← Category.assoc,h,Category.assoc]) (by rw [← g,← Category.assoc,h,Category.assoc])⟩
  have hv := (chain' v).rep.base s.flip
  rw [← e,← add_zero (wordDim v : ℤ)]
  exact .precomp hv ((chain' v).bound.base s.flip) ((BProper.of_comp (e.symm ▸ hf) hv).rel_mono)

end OAI.NumberTheory.Langlands.LatticeModifications
