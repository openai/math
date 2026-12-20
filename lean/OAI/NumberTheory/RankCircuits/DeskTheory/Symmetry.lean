module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Kit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)


namespace Kit

variable {k : Kit C} (c d : Ctx k.flow)

/-- Labels split over the two components. -/
def prodLabel : labels (c.prod d) ≃ labels c × labels d :=
  Equiv.sumPiEquivProdPi (fun i => (item (c.prod d) i).Ω)

lemma rig_prod_port (s t) (a : labels (c.prod d)) :
    (rig (c.prod d) (Sum.elim s t)).port a =
      ((rig c s).port ((prodLabel c d) a).1, (rig d t).port ((prodLabel c d) a).2) := by
  apply (c.prod d).symbols.injective
  rw [rig_port]
  funext i
  rcases i with i | i
  · exact (rig_sym c s ((prodLabel c d) a).1 i).symm
  · exact (rig_sym d t ((prodLabel c d) a).2 i).symm

lemma prod_iso (s t) :
    (rig (c.prod d) (Sum.elim s t)).Iso ((rig c s).prod (rig d t)) (.refl _)
      (prodLabel c d) where
  shot a := by
    rw [rig_shot, Reel.prod_shot, rig_shot, rig_shot]
    rw [Fintype.sum_sum_type]
    simp only [Shot.prod, map_add, map_sum, Shot.pull_pull]
    rfl
  port := funext (rig_prod_port c d s t)

lemma prod_zero_iso :
    (rig (c.prod d) 0).Iso ((rig c 0).prod (rig d 0)) (.refl _) (prodLabel c d) := by
  have eq : (0 : (c.prod d).I → ℝ) = Sum.elim (0 : c.I → ℝ) (0 : d.I → ℝ) := by
    funext i; cases i <;> rfl
  rw [eq]
  exact prod_iso c d 0 0

lemma ent_prod (f : c.Ω × d.Ω → α) :
    (c.prod d).ent f = ((rig c 0).prod (rig d 0)).H f := by
  rw [ent_eq]
  exact (prod_zero_iso c d).H ((rig_ready c).roll.prod (rig_ready d).roll) f

lemma Q_prod (v) (s) (t) (u) :
    (c.prod d).Q v (Sum.elim s t) u =
      (k.lab v).pay ((rig c s).prod (rig d t)) u := by
  rw [Q_eq]
  exact (k.lab v).pay_iso_same (prod_iso c d s t)
    ((rig_run c s).prod (rig_run d t)) u

lemma prod_add (v) (s) (t)
    (u : Test (ports S v) c.Ω) (w : Test (ports S v) d.Ω) :
    (c.prod d).Q v (Sum.elim s t) (u.pull Prod.fst + w.pull Prod.snd) =
      c.Q v s u + d.Q v t w := by
  rw [Q_prod,Q_eq,Q_eq]
  exact Lab.pay_prod _ (rig_run c s) (rig_run d t) u w

abbrev fiber (x : k.flow.Desk) := (st x.2).Ω

lemma item_iso {x y : k.flow.Desk} (h : x = y) :
    (st x.2).reel.Iso (st y.2).reel
      (.cast (congrArg k.flow.Sym h)) (.cast (congrArg fiber h)) := by
  cases h; exact Reel.Iso.refl _

section Reindex
variable (a : c.I ≃ d.I) (b : c.Ω ≃ d.Ω)
  (ha : ∀ i, c.desk i = d.desk (a i))
  (hb : ∀ i x, cast (congrArg k.flow.Sym (ha i)) (c.sym i x) = d.sym (a i) (b x))

def indexLabel (ha : ∀ i, c.desk i = d.desk (a i)) : labels c ≃ labels d :=
  (Equiv.piCongrRight (fun i => Equiv.cast (congrArg fiber (ha i)))).trans
    (Equiv.piCongrLeft (fun j => (item d j).Ω) a)

lemma indexLabel_apply (r : labels c) (i : c.I) :
    indexLabel c d a ha r (a i) =
      Equiv.cast (congrArg fiber (ha i)) (r i) := by
  rw [indexLabel, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]; rfl

include hb

lemma reindex_iso (s : d.I → ℝ) :
    (rig c (s ∘ a)).Iso (rig d s) b (indexLabel c d a ha) where
  shot t := by
    rw [rig_shot,rig_shot,map_sum]
    apply Fintype.sum_equiv a
    intro i
    have q : (item c i).reel.Iso (item d (a i)).reel _ _ := item_iso (ha i)
    have e : proj (a i) ∘ indexLabel c d a ha =
        Equiv.cast (congrArg fiber (ha i)) ∘ proj i :=
      funext (fun r => indexLabel_apply c d a ha r i)
    rw [q.shot, ← Shot.pull_shift, Shot.pull_pull, Shot.pull_pull, e]
    rfl
  port := by
    funext r
    apply d.symbols.injective
    funext j
    obtain ⟨i,rfl⟩ := a.surjective j
    change d.sym (a i) (b ((rig c (s ∘ a)).port r)) =
      d.sym (a i) ((rig d s).port (indexLabel c d a ha r))
    rw [← hb i, rig_sym, rig_sym,indexLabel_apply]
    exact (item_iso (ha i)).comm _

lemma reindex (v) (s : d.I → ℝ) (t : Test (ports S v) d.Ω) :
    c.Q v (s ∘ a) (t.pull b) = d.Q v s t := by
  rw [Q_eq,Q_eq]
  exact Lab.pay_iso _ (reindex_iso c d a b ha hb s) (rig_run d s) _

end Reindex
end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
