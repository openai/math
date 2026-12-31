module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# The quotient page on plain words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Dust Supply

lemma Supply.Tokens.Plain.empty_dust {A : Tokens} (h : A.Plain) (T : Tray) :
    T.dust A = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
  obtain ⟨t,ht,hj⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨_,_,p,-⟩ := Token.grains_eq hj
  exact h t ht _ p

variable {K : Ac.{0}} [Tensor K]

lemma Dust.Chart.bill_arrowEq [ChartKit]
    {N : Ac.{0}} [Tensor N] {m : Mill K Badge} {G : TFun K N}
    {g : Chart m G} {T : Tray} {A : Tokens}
    (names : T.Names) (valid : g.Valid T.badges) (flat : g.weave.Flat T.badges)
    (h : A ⊆ T.kit.tokens) (p : A.Plain) :
    ArrowEq (g.bill T A) (g.π (T.base A)) := by
  have eq : (g.gear T).v (deg A) = (g.base (T.base A)).v := by
    have e := Book.grade_spec (ChartKit.weaveBook names valid.signed)
    apply (e.2.obj h).trans
    change g.weave.v (T.cell A) = _
    rw [Tray.cell, p.empty_dust T]
    exact (flat _ (names.base_sub h) (Bits.top _)).src
  rw [Chart.bill, dite_eq_left eq.symm]
  exact castArrow_arrowEq ..

lemma ArrowEq.split_over {C : Ac} {X Y X' Y' : C} {f : Mor X Y} {g : Mor X' Y'}
    (h : ArrowEq f g) (s : Mor Y' X') (e : s ≫ₐ g = Langlands.aid _) :
    ∃ t, t ≫ₐ f = Langlands.aid _ := by
  cases h; exact ⟨_, e⟩

namespace Costume.Ready

variable [ChartKit] {E : Costumer K} {S : Script} {x : Costume E S}
  (r : x.Ready) {a b : S.Record} {A : Tokens} (s : a.Sound)

include r s

lemma bill_arrowEq (h : A ⊆ a.tray.kit.tokens) (p : A.Plain) :
    ArrowEq (x.bill a A) ((x.chart a).π (a.tray.base A)) :=
  Chart.bill_arrowEq s.names (r.valid a s) (r.flat a s) h p

lemma bill_split (h : A ⊆ a.tray.kit.tokens) (p : A.Plain) :
    ∃ f, f ≫ₐ x.bill a A = aid _ :=
  (r.bill_arrowEq s h p).split_over _ ((r.valid a s).quotient.split (s.names.base_sub h))

lemma bill_agrees (t : b.Sound) (e : b.Enlarges a)
    (h : A ⊆ a.tray.kit.tokens) (p : A.Plain) :
    ArrowEq (x.bill a A) (x.bill b A) := by
  refine (r.bill_arrowEq s h p).trans (ArrowEq.trans ?_
    (r.bill_arrowEq t (h.trans (Tray.tokens_mono e.sub)) p).symm)
  rw [← Tray.base_eq t.names e.sub h]
  exact ((r.agrees s t e).base (s.names.base_sub h)).down

end Costume.Ready

lemma Costumer.currency_agrees {E : Costumer K} {T T' : Tray} {A : Tokens}
    (ag : Mill.Agrees T.badges (E.mill T) (E.mill T'))
    (s : T ⊆ T') (ns : T.Names) (nt : T'.Names)
    (h : A ⊆ T.kit.tokens) :
    E.currency T A = E.currency T' A := by
  unfold Costumer.currency
  rw [← Tray.base_eq nt s h]
  exact ag.base.obj (ns.base_sub h)

lemma Costumer.On.currency {E : Costumer K} (e : E.On) {T T' : Tray} {A : Tokens}
    (nt : T'.Names) (s : T ⊆ T') (h : A ⊆ T.kit.tokens) :
    E.currency T A = E.currency T' A :=
  currency_agrees (e.agrees nt s) s (Set.InjOn.mono s nt) nt h

lemma Costume.Ready.currency {E : Costumer K} {S : Script} {x : Costume E S}
    (r : x.Ready) {a b : S.Record} {A : Tokens}
    (s : a.Sound) (t : b.Sound) (e : b.Enlarges a) (h : A ⊆ a.tray.kit.tokens) :
    E.currency a.tray A = E.currency b.tray A :=
  Costumer.currency_agrees (r.agrees s t e).ambient e.sub s.names t.names h

end OAI.NumberTheory.Langlands.LatticeModifications
