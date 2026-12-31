module

public import OAI.NumberTheory.Langlands.LatticeModifications.FrameOverlap
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Corr.Splice
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.FrameOverlapClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatricesTheorem

/-!
# Evaluated composition, concatenation and frame-variable formulas

Capsule for reading the operation representation as cycles themselves.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete.Readback
open AG Space Corr
open scoped AG.Concrete

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
  {n : ℕ} {E : Type} [Finite E]
  {u v w s : List (Step n E)}
  {S : Space k} [Good S] (t : S ⟶ latSpace p k n E) (x : CH S)

variable (p k u v) in
abbrev π := pair.fst p k u v ≫ chain.src ..

/-- Evaluate on mixed space. -/
def see (α : Corr p k u v) : CH (pb (π p k u v) t) :=
  (rel α).act (pb.isPullback ..) x

theorem reads (D : View p k n E) {N} (hi : D.r.High N)
    {t} (lift : D.Lifts t) [Good D.S] {x : CH D.S} (hx : Duality x D.m)
    {i} (range : i + (wordDim v : ℤ) < N) :
    Good (pb (π p k u v) t) ∧
    Set.BijOn (see t x) {α : Corr p k u v | α.HasDegree i}
      (grade (pb (π p k u v) t) (D.m + wordDim u - i)) := by
  have H := exchange_theorem p k n E
  have := H.proper
  have := H.orientation
  obtain ⟨g, h⟩ := (H.evaluation.read D hi lift).2.2 u v
  rw [show D.m + wordDim u - i = D.m - (-(wordDim u : ℤ) + i) by omega]
  refine ⟨g, (h hx _ (by omega)).comp (f := rel) ⟨fun _ => rel_degree, rel_injective.injOn, ?_⟩⟩
  exact fun β hb => ⟨ofRel β, by
    have h := ofRel_degree hb
    rwa [show -(wordDim u : ℤ) + i + wordDim u = i by omega] at h, rel_ofRel β⟩

section
variable {L X Y U V : Space k} (f : X ⟶ L) (g : V ⟶ U) (h : Y ⟶ L)
  (a : X ⟶ U) (b : pb g a ⟶ Y) (e : b ≫ h = pb.snd .. ≫ f) (t : S ⟶ L)

include e in
/-- Project to output over S. -/
def out : pb g (pb.fst f t ≫ a) ⟶ pb h t :=
  pb.lift (pb.lift (pb.fst ..) (pb.snd .. ≫ pb.fst ..)
    (by rw [Category.assoc, pb.condition]) ≫ b) (pb.snd .. ≫ pb.snd ..) (by
      rw [Category.assoc, e, ← Category.assoc, pb.lift_snd, Category.assoc,
        pb.condition, Category.assoc])

omit [IsAlgClosed k] in
private theorem via (α : Op f) (β : Op g) (hf : BRep f) (hg : BRep g)
    (hh : BRep h) (hb : BProper b) :
    BProper (out f g h a b e t) ∧ ∃ _ : Good (pb f t),
      (Op.bind a b e α β).act (pb.isPullback h t) x =
        push (out f g h a b e t)
          (β.act (pb.isPullback ..) (α.act (pb.isPullback f t) x)) := by
  let i : pb g (pb.fst f t ≫ a) ⟶ pb g a :=
    pb.lift (pb.fst ..) (pb.snd .. ≫ pb.fst ..) (by rw [Category.assoc, pb.condition])
  have Q : IsPullback i (pb.snd ..) (pb.snd ..) (pb.fst ..) :=
    .of_right (pb.isPullback ..) rfl (pb.isPullback ..)
  have T := Q.paste_vert (pb.isPullback ..)
  have R : IsPullback i (out f g h a b e t) b (pb.fst ..) :=
    .of_bot (by rw [e]; exact T) rfl (pb.isPullback ..)
  have := hf (pb.isPullback f t)
  refine ⟨hb.base R, this, ?_⟩
  rw [Op.bind_apply, Op.post_act _ hb hh _ R (by rfl) T,
    Op.thenOp_act _ _ hf (hg.base (pb.isPullback ..)) (pb.isPullback ..) Q, Op.base_act]
  rfl

end

private theorem rep : BRep (π p k u v) := by
  have H := exchange_theorem p k n E
  have := H.orientation
  exact (H.proper.proper ..).rep.comp (chain.src_proper ..).rep

theorem concat (α : Corr p k u v) (β : Corr p k w s) :
    let j := out (π p k u v) (π p k w s) (π ..)
      (pair.fst .. ≫ chain.tgt ..) (splice ..) rfl t
    BProper j ∧ ∃ _ : Good (pb (π p k u v) t),
      see t x (tensor α β) =
        push j ((rel β).act (pb.isPullback ..) (see t x α)) := by
  have H := (exchange_theorem p k n E).splicing
  unfold see
  rw [H.concat]
  exact via x _ _ _ _ _ _ _ _ _ rep rep rep (H.splice_proper ..)

/-- The legs to chains in a mixed space. -/
def first : pb (π p k u v) t ⟶ pb (chain.src p k u) t :=
  pb.lift (pb.fst .. ≫ pair.fst ..) (pb.snd ..) (by
    rw [Category.assoc]; exact pb.condition ..)

def second : pb (π p k u v) t ⟶ pb (chain.src p k v) t :=
  pb.lift (pb.fst .. ≫ pair.snd ..) (pb.snd ..) (by
    rw [Category.assoc, ← pair.condition_src]; exact pb.condition ..)

variable (u v w) in
/-- From mixed triple to right pair. -/
def toRight :
    pb (pair.fst p k v w) (pb.fst (π p k u v) t ≫ pair.snd ..) ⟶ pb (π p k v w) t :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ pb.snd ..) (by
    unfold π
    rw [← Category.assoc, pb.condition, Category.assoc, Category.assoc,
      ← pair.condition_src, Category.assoc]
    congr 1; exact pb.condition ..)

theorem compose {m} (hx : Duality x m) (α : Corr p k u v) (β : Corr p k v w) :
    let j := out (π p k u v) (pair.fst p k v w) (π ..)
      (pair.snd ..) (outer ..) rfl t
    let y := (chain.orient p k v).act (pb.isPullback _ t) x
    BProper j ∧
      ∃ (_ : Good (pb (chain.src p k v) t)) (_ : Good (pb (π p k u v) t))
        (sq : IsPullback (toRight u v w t) (pb.snd ..) (first t) (second t)),
      Duality y (m + wordDim v) ∧
      see t x (thenCorr α β) =
        push j ((Op.fromClass y (first t) (see t x β)).act sq (see t x α)) := by
  intro j y
  have F : IsPullback (pb.fst (π p k v w) t) (first t) (pair.fst ..) (pb.fst ..) :=
    .of_bot (pb.isPullback ..) rfl (pb.isPullback ..)
  have sq : IsPullback (toRight u v w t) (pb.snd ..) (first t) (second t) :=
    .of_right (pb.isPullback ..)
      (pb.hom_ext (pb.condition (pair.fst ..) (pb.fst .. ≫ pair.snd ..)) rfl) F

  have H := exchange_theorem p k n E
  have := H.orientation
  have hv := chain.orient_strong p k v
  have hf := (H.proper.proper v w).rep
  have g := hv.rep (pb.isPullback _ t)
  have := hf F
  have d : Duality y (m + wordDim v) := by
    simpa only [sub_neg_eq_add, Op.base_eval] using hx.strong (hv.base (pb.isPullback _ t))

  have divide : Op.fromClass y (first t) (see t x β) = β.base F := by
    apply d.ext
    rw [d.fromClass_eval, Op.base_eval]
    exact Op.thenOp_act (chain.orient ..) β hv.rep hf (pb.isPullback _ t) F x

  obtain ⟨prop, g', h⟩ := via x _ _ _ _ (outer ..) rfl t (rel α) β rep hf rep
    (H.splicing.outer_proper ..)
  refine ⟨prop, g, g', sq, d, ?_⟩
  rw [divide, Op.base_act, see, H.splicing.compose]
  exact h

open FrameOverlap

/-- Characterize action on a test by intersection after adjoining variables. -/
theorem insert (D : View p k n E) {N} (hi : D.r.High N) {t} (lift : D.Lifts t)
    [Good D.S] {x : CH D.S} (hx : Duality x D.m)
    {Y : Space k} {f : Y ⟶ latSpace p k n E} {b} (hf : Framed f b)
    {α : Op f} {i} (ha : α.HasDegree i)
    {U : Space k} [Good U] (r : U ⟶ latSpace p k n E)
    {y : CH U} {j d} (hy : y ∈ grade U j)
    (dim : DimLE U d) (high : d + b < j - i + N)
    {h} (pos : 0 < h) (P : (isoJet.gd p k n E (h : ℕ)).Action f)
    (c : Compare t r D.l h) :
    ∃ (_ : Good (pb f t)) (_ : Good (pb f r)) (_ : Good (overlap t r D.l)),
      (∃ (ι : Op (FrameOverlap.right t r D.l)) (a : ℤ), ι.Strong a) ∧
      ∀ {ι : Op (FrameOverlap.right t r D.l)} {a}, ι.Strong a → ∀ z,
        (z = α.act (pb.isPullback f r) y ↔
         z ∈ grade (pb f r) (j - i) ∧
         ι.act (c.rightSquare P).flip z =
           (Op.fromClass x (pb.snd f t) (α.act (pb.isPullback f t) x)).act
             (leftSquare ..) (ι.eval y)) := by
  have := (exchange_theorem p k n E).acyclic
  have vis := view_transparent D hi lift
  obtain ⟨ξ, _, w⟩ := opens r vis
  have gt := hf.rep (pb.isPullback f t)
  have gr := hf.rep (pb.isPullback f r)
  have go := w.rep.source
  refine ⟨gt, gr, go, ⟨ξ, _, w.toStrong⟩, fun {ι} {_} ok z => ?_⟩
  have mem := ha (pb.isPullback f r) hy
  have e := c.read_using P pos hf.rep ι α y hx
  exact ⟨by rintro rfl; exact ⟨mem, e⟩, fun hz =>
    detect r vis ok (c.rightSquare P).flip (hf.bound (pb.isPullback ..) _ dim) high
      hz.1 mem (hz.2.trans e.symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete.Readback
