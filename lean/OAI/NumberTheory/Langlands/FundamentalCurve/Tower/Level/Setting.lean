module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Hand
public import OAI.NumberTheory.Langlands.ED.BoxArrow

/-!
# Setting an air to mixed evaluations
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open CategoryTheory.Langlands

open ArithmeticIntersections Arith HeckeLFunctions Align
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
open Pairing ED Forms
variable [Division] [Algebra K0 B.k] [L.BenchKit] [L.Running]
open scoped BenchKit
variable {X Y : L.Spool} {d : Type} [Fintype d]
variable {e : Type} [Fintype e] {G : Diagram e L.H.B}

/-- Mixed air requirement on slots. -/
@[expose] public def Setting (s : Air d X) (q : Air (d ⊕ e) (X.tensor Y))
    (G : Diagram e L.H.B) : Prop :=
  ∃ (j : ∀ V, Wrap (G V) Y)
    (c : ∀ z, Splitting (tensorBi _) Set.univ Set.univ (s.slot z) G (q.slot z)),
    (∀ V, (j V).Strict) ∧
      ∀ z W V, (q.g z).e (Width.sum W V) =
        (L.H.gen.iso ((c z).iso trivial trivial)).trans (((s.g z).e W).tensor (j V))

public lemma Setting.box {s : Air d X} {q : Air (d ⊕ e) (X.tensor Y)}
    (h : Setting s q G) (k : q.Good) (z) :
    IsBox L.hScalar.target (tensorBi _) Set.univ Set.univ (s.slot z) G (q.slot z) := by
  obtain ⟨_,c,_⟩ := h
  exact ⟨by rw [joint_univ]; exact (k.hor z).pencil,⟨c z⟩⟩

namespace Scene.Good

variable [Division.Laws] [PencilExtension.{0}]
variable {D : Set (Width d)} {s : Scene d X} {q : Air (d ⊕ e) (X.tensor Y)}

public theorem setting (hv : L.hScalar.Valid) (h : s.Good D)
    (hq : q.Good) (hy : Y.h.rank = 1) (k : Setting s.air q G)
    {P C} (p : IsBox L.hScalar.target (tensorBi _) D Set.univ s.tape G P)
    (b : IsBox L.hScalar.target (tensorBi _) D Set.univ s.cap G C) :
    ∃ f g,
      let s' : Scene _ _ := ⟨q,P,C,f,g⟩
      s'.Good (joint D Set.univ) ∧ ∀ W ∈ D, ∀ V, Hand (s.page W) (s'.page (W.sum V)) := by
  have u := h.upper
  have u' := u.joint (Upper.univ (d := e))
  obtain ⟨j,c,hj,e⟩ := k
  obtain ⟨f,hf,ef⟩ := extend_fix p.pencil b.pencil p.splitting b.splitting
    hv h.tape.domain (by rfl) (by rfl) h.fix
  choose g hg eg using fun z => extend_fix p.pencil
    ((hq.hor z).pencil.mono p.pencil.domain (Set.subset_univ _))
    p.splitting (c z) hv h.tape.domain (by rfl) (Set.subset_univ _) (h.varEval z)
  exact ⟨f,g,⟨u',hq,p.pencil,b.pencil,
    epic_fix b.pencil _ _ hv u (by rfl) (by rfl) h.epi hf ef,hf,hg⟩,
    fun W w V => Hand.split (hj V) hy (ef W w V) (fun z => eg z W w V) (fun z => e z W V)⟩

end Scene.Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
