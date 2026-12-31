module

import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Tax
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.AG.Functor

/-!
# A tax on a precise support

Statements about supported Euler numbers on perfectly quasi-projective
schemes, for comparison of localized charges. Use an exact closed carrier
for a support. We have a real Picard class for use on the carrier, that
actually comes from the ambient space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen

open Langlands
open _root_.CategoryTheory Langlands.AG Space Lintel

variable {k : Type} [Field k]

structure Mark (X : Space k) where
  L : QC.Line X
  s : L.sheaf.Sec

variable {X Y Z F : Space k} {n : ℕ}

def Mark.pull (D : Mark X) (f : Y ⟶ X) : Mark Y :=
  ⟨D.L.pull f, D.s.pull f⟩

abbrev Mark.zeros (D : Mark X) := D.s.zeroSet

lemma Mark.pull_zeros (D : Mark X) (f : Y ⟶ X) :
    (D.pull f).zeros = ptMap f ⁻¹' D.zeros := D.s.zeroSet_pull f

variable [ChowBM k]

structure Exact (D : Mark X) (i : F ⟶ X) : Prop where
  pqp : PerfectQP F
  closed : ClosedImm i
  proper : BProper (toPt F)
  range : Set.range (ptMap i) = D.zeros

variable [Biv (Space k)] [Orientation k] [ChernAPI k]

def toll (n : ℕ) (D : Mark X) (i : F ⟶ X) [Good X] [Good F] (x : Fee X) (z : CH X) : ℝ :=
  tax (List.replicate n (send i x)) ((eulerAt D.s i).eval z)

/-- The localized charge, witnessed on a proper exact carrier. -/
def Charge (n : ℕ) (D : Mark X) (x : Fee X) (z : CH X) (q : ℝ) : Prop :=
  ∃ F, ∃ i : F ⟶ X, Exact D i ∧
    ∃ (_ : Good X) (_ : Good F), toll n D i x z = q

variable [Good (pt k)] [CycleAPI k] [CarrierAPI k] [FlatAPI k] [TotalChowAPI k]
  {D : Mark X} {i : F ⟶ X} {j : Y ⟶ F}

lemma toll_post [Good X] [Good F] [Good Y] (hi : ClosedImm i) (hj : ClosedImm j)
    (hp : BProper (toPt F))
    (h : D.zeros ⊆ Set.range (ptMap i))
    (hs : D.zeros ⊆ Set.range (ptMap (j ≫ i))) (x z) :
    toll n D i x z = toll n D (j ≫ i) x z := by
  unfold toll
  rw [← eulerAt_post D.L.isLine D.s (hj.comp hi).carries hs hi.carries h j rfl,
    Op.post_eval _ hj.carries.proper hi.carries.rep, tax_push hj.carries.proper hp,
    List.map_replicate, send_comp]

variable [ChartChow k] [ChartChowAPI k] [ChartedAPI k] {x : Fee X} {z : CH X} {q q' : ℝ}

lemma toll_charge [Good X] [Good F] (hf : PerfectQP F) (hi : ClosedImm i)
    (hp : BProper (toPt F)) (h : D.zeros ⊆ Set.range (ptMap i)) :
    Charge n D x z (toll n D i x z) := by
  have cl := (D.s.isClosed_zeroSet D.L.isLine.isBundle).preimage (continuous_ptMap i)
  let j := (F.red (ptMap i ⁻¹' D.zeros)).ι
  have e : Set.range (ptMap (j ≫ i)) = D.zeros := by
    unfold j
    rw [ptMap_comp', Set.range_comp, range_red, Set.image_preimage_eq_inter_range,
      Set.inter_eq_left.mpr h]
  have p := hf.red cl.isLocallyClosed
  have := p.good
  have c := hf.charted.red_closed cl
  refine ⟨_, j ≫ i, ⟨p, c.comp hi, ?_, e⟩, inferInstance, inferInstance,
    (toll_post hi c hp h e.ge x z).symm⟩
  exact c.carries.proper.comp hp

lemma Charge.unique (h : Charge n D x z q) (h' : Charge n D x z q') (hx : PerfectQP X) :
    q = q' := by
  obtain ⟨F, i, s, Xg, Fg, rfl⟩ := h
  obtain ⟨F', i', s', -, Fg', rfl⟩ := h'
  have r := pb.isPullback i i'
  have := (s.pqp.pullback s'.pqp hx.charted r).good

  have e : Set.range (ptMap (pb.fst i i' ≫ i)) = D.zeros := by
    rw [ptMap_comp', Set.range_comp, r.range_ptMap, Set.image_preimage_eq_inter_range,
      s.range, s'.range, Set.inter_self]
  rw [toll_post s.closed (s'.closed.base r.flip) s.proper s.range.ge e.ge]
  rw [r.w] at e ⊢
  exact (toll_post s'.closed (s.closed.base r) s'.proper s'.range.ge e.ge x z).symm

namespace Charge

variable {f : Y ⟶ X} {z' : CH Y}

lemma lift (h : Charge n D x z q) (hx : PerfectQP X) (hy : PerfectQP Y)
    (move : BProper f ∧ push f z' = z ∨ Etale f ∧
      (∀ {F} (i : F ⟶ X), Exact D i → IsIso (pb.fst i f)) ∧ etPull f z = z') :
    Charge n (D.pull f) (send f x) z' q := by
  obtain ⟨F, i, s, Xg, Fg, rfl⟩ := h
  let a := pb.fst i f
  have r := pb.isPullback i f
  have := hy.good
  have p := s.pqp.pullback hy hx.charted r
  have := p.good
  have key : BProper a ∧
      (eulerAt D.s i).eval z = push a ((eulerAt D.s i).act r z') := by
    rcases move with ⟨hf, rfl⟩|⟨hf, e, rfl⟩
    · exact ⟨hf.base r.flip, Op.natural _ r (.id_horiz _) hf
        (Category.comp_id _) (Category.comp_id _) r.w z'⟩
    · have : IsIso a := e i s
      have he : etPull a ((eulerAt D.s i).eval z) =
          (eulerAt D.s i).act r (etPull f z) :=
        etPull_act hx s.pqp hy _ (.id_horiz _) hf r z
      refine ⟨.iso _, ?_⟩
      rw [← he]

      obtain ⟨u, eu⟩ := (push_bijective a).2 ((eulerAt D.s i).eval z)
      have sq : IsPullback (𝟙 _) (𝟙 _) a a := .of_horiz_isIso (by simp)
      rw [← eu, etPull_push s.pqp p p (hf.base r.flip) sq (.iso _),
        BMLaws.push_id, etPull_id p]

  refine ⟨_, _, ⟨p, s.closed.base r, ?_, ?_⟩, inferInstance, inferInstance, ?_⟩
  · exact key.1.comp s.proper
  · rw [r.flip.range_ptMap, s.range, D.pull_zeros]
  unfold toll
  rw [key.2, tax_push key.1 s.proper, List.map_replicate,
    ← Op.base_eval, eulerAt_base D.L.isLine D.s s.closed.carries s.range.ge r,
    ← send_comp, ← send_comp, ← r.w]
  rfl

omit [Good (pt k)] [ChartedAPI k] [ChartChow k] [ChartChowAPI k] in
lemma replace [EulerOnAPI k] (h : Charge n D x z q) {D' : Mark X} {x'}
    (iso : D.L.sheaf ≅ D'.L.sheaf) (sec : D'.s = D.s.map iso.hom)
    (fee : ∀ {F} (i : F ⟶ X), Exact D i → send i x = send i x') :
    Charge n D' x' z q := by
  obtain ⟨F, i, s, xg, fg, rfl⟩ := h
  have e : D'.zeros = D.zeros := by
    unfold Mark.zeros; rw [sec, D.s.zeroSet_iso]
  refine ⟨F, i, ⟨s.pqp, s.closed, s.proper, s.range.trans e.symm⟩, xg, fg, ?_⟩
  unfold toll
  rw [sec, fee i s, eulerAt_iso D.L.isLine D'.L.isLine D.s s.closed.carries s.range.ge]

end Charge
end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
