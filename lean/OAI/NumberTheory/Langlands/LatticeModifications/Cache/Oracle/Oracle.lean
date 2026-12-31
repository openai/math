module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.CacheOracle
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle.Fold
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.SelfTest

/-!
# Proof of the Oracle Law

* The rational observation points are countable. At each one a
  countable subfamily of masks suffices to generate the assembly
  (`Row.Assembled.countable`). Take their union.
* This permits lifting arrows **out** by the generator criterion
  `oneGrid` applied to finite packs.
* To lift a row, first lift its target and the claims from a countable
  subsystem containing this spanning system. Fold claims over each
  of a sequence of successively finer finite partitions; total liabilities
  are affordable and so the sky path gives the lift.
* To capture one more arrow (a claim), lift again with its mask included.
  Compare to the first lift over the spanning system by the generator
  criterion, then factor the claim through the comparison by corner
  detection (`path.factor`).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
open _root_.CategoryTheory Flight

section
variable {ι : Type} {C D : TriCat.{0}} {E : Ac.{0}}
  [Abel E] [Measured E] {s : Sky ι D E}
variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
variable {F : C ⥤ D}

private lemma payoff (k : s.Path F) (r : Row M D) (ar : Array s Ω r) :
    Mask.Add r.cash ∧ ∀ i, r.cash (Ω ⊓ i) = r.cash i := by
  obtain ⟨a,le,⟨b,t⟩,h⟩ := ar
  obtain ⟨_,_,asm⟩ := h 0 le.nonpos
  let := obsAdd s 0
  have eq {f g : r.src ⟶ r.tgt} (e : (observe s 0).map f = (observe s 0).map g) :
      f = g := k.faithfulTop ⟨a,le,b⟩ (t.mono le.nonpos) f g e
  refine ⟨⟨eq ?_,fun {_ _} d => eq ?_⟩,fun i => eq (asm.supp i)⟩
  · rw [Functor.map_zero]; exact asm.add.bot
  · rw [Functor.map_add]; exact asm.add.add d

variable [Finite ι] [LengthComplete E]

private lemma spanning {r : Row M D} {a : ι → ℚ}
    (h : ∀ x, a ≤ x → (r.map (observe s x)).Assembled Ω) :
    ∃ u : Set M, u.Countable ∧ Spans s a u r.cash := by
  choose v c e using fun x : {x // a ≤ x} => (h _ x.prop).countable
  refine ⟨⋃ x, v x,Set.countable_iUnion c,?_⟩
  intro x hx Z f g eq
  exact e ⟨x,hx⟩ f g fun i hi => eq i (Set.mem_iUnion.mpr ⟨_,hi⟩)


private lemma arrow (k : s.Path F) {r t : Row M C} (f : r.src ⟶ t.src)
    (hr : Array s Ω (r.map F)) (ht : s.Lit 0 (F.obj t.tgt))
    (h : ∀ x, 0 ≤ x →
      (r.map (stage s F x)).Pass (t.map (stage s F x)) ((stage s F x).map f)) :
    ∃! g : r ⟶ t, g.src = f := by
  obtain ⟨a,le,⟨b,d⟩,ass⟩ := hr
  obtain ⟨u,c,sp⟩ := spanning ass
  choose v e using h
  have comm (i x hx) :
      (stage s F x).map (r.cash i) ≫ (v x hx).tgt =
        (stage s F x).map (f ≫ t.cash i) := by
    rw [Functor.map_comp,← e x hx]
    exact (v x hx).comm i
  obtain ⟨g,hg⟩ := descend k c (b.mono le.nonpos) (d.mono le.nonpos) ht r.cash
    (sp.mono le.nonpos) (fun x hx => (v x hx).tgt) _ (fun i _ => comm i)
  have sq (i) : r.cash i ≫ g = f ≫ t.cash i := by
    apply k.faithful ⟨a,le,b⟩ ht
    change (stage s F 0).map _ = (stage s F 0).map _
    rw [Functor.map_comp,hg 0 le_rfl,comm]
  refine ⟨⟨f,g,sq⟩,rfl,?_⟩
  intro g' e'
  refine Row.hom_ext _ _ e' (k.faithful ⟨a,le,d⟩ ht g'.tgt g (sp _ le.nonpos _ _ ?_))

  intro i _
  change (stage s F 0).map (r.cash i) ≫ (stage s F 0).map g'.tgt =
    (stage s F 0).map (r.cash i) ≫ (stage s F 0).map g
  rw [← Functor.map_comp,← Functor.map_comp,g'.comm,e',sq]

private theorem power (k : s.Path F) : Power s F Ω where
  extend := arrow k
  lift r ar B i μ add budget fee := by
    obtain ⟨pa,supp⟩ := payoff k r ar
    obtain ⟨a,le,⟨b,t⟩,ass⟩ := ar
    obtain ⟨u,c,sp⟩ := spanning ass
    let q := fun j => i.hom ≫ r.cash j
    have pad : Mask.Add q := by
      unfold q
      exact ⟨by rw [pa.bot,Limits.comp_zero],
        fun _ _ d => by rw [pa.add d,Preadditive.comp_add]⟩
    have sq : Spans s a u q := sp.more fun j hj =>
      ⟨j,hj,i.inv,(i.inv_hom_id_assoc _).symm⟩
    obtain ⟨l⟩ := liftAll k le (b.of_iso i.symm) t pad
      (fun j => by simp only [q,supp]) add fee budget c sq
    refine ⟨l.Z,l.r,Row.isoMk i l.e (fun j => l.sq j trivial),rfl⟩

end

public theorem law : OracleLaw where
  power k _ := power k
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle
