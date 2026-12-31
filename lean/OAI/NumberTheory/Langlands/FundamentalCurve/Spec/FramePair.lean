module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameComm
public import OAI.NumberTheory.Langlands.ED.Diagram.Boxing.Box
public import OAI.NumberTheory.Langlands.LabelTensor
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.ED.Diagram.PostIso.Post
import OAI.NumberTheory.Langlands.ED.Diagram.Generate
import OAI.NumberTheory.Langlands.Meter.Proj
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.CocycleCalculus
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ED.Diagram.PostIso
import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Measure
import OAI.NumberTheory.Langlands.ED.BoxBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weave in crossing diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith
open scoped Ac

variable {R : Arith} {Y Y' G : Type} [MeasurableSpace Y] [MeasurableSpace Y']
  [MeasurableSpace G]


theorem rankCC [R.Full] (A : R.B) : RankCC ((wires R).pred A) :=
  inferInstanceAs (RankCC (Sb (R.gen A)))

attribute [local instance] rankCC

section

variable {A B : R.B} {m : Label A Y}

theorem iso_back (m : Label A Y) (i : IsoA A B) :
    (m.iso i).iso i.symm = m := by
  apply Meter.ext
  intro E he
  let j := R.gen.iso i
  change j.inv.push (j.hom.push (m.cell E)) = _
  rw [← Mor.seq_push, j.hom_inv]; simp

theorem Integral.of_iso {i : IsoA A B} (h : Integral (m.iso i)) : Integral m := by
  rw [← iso_back m i]
  exact h.iso _

theorem Integral.generic (h : Integral m) {E} (he : MeasurableSet E) :
    m.proj E = R.gen.map (project m E) := by
  have p := h.isProject he
  apply Meter.proj_eq_of_range _ he _ p.range.le
  have i : (R.gen.map (project m E)).Idem := by
    unfold Mor.Idem
    rw [← AF.map_seq, p.idem]
  rw [i.range_compl, p.ker]

end


variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {X : Diagram (d ⊕ d') R.B} {s : Scalar R}

section
open Diagram

variable {A : Diagram d R.B} {B : Diagram d' R.B}
  (i : Boxing A B X)

abbrev OnPair (m : Label (A 0 ⊗ₒ B 0) Y) :=
  X.Paints (m.iso (baseSplit i).symm)

variable {m : Label (A 0 ⊗ₒ B 0) Y}

theorem integral_pair (h : OnPair i m) : Integral m :=
  (integral_proj h).of_iso

theorem test_sq (h : Integral m) {E} (he : MeasurableSet E) :
    (m.iso (baseSplit i).symm).proj E ≫ₐ R.gen.map i.base.hom =
      R.gen.map i.base.hom ≫ₐ R.gen.map (project m E) := by
  rw [(h.iso _).generic he, h.project_iso _ he,
      ← AF.map_seq, ← AF.map_seq]
  simp [Boxing.base, baseSplit]

variable [R.Full] [PencilExtension.{0}] (hx : s.Family Set.univ X)
include hx

theorem prod_pair {m' : Label (A 0 ⊗ₒ B 0) Y'} (h : OnPair i m) (h' : OnPair i m')
    (j : m.Joint m') : OnPair i (m.prod m') := by
  unfold OnPair Meter.iso
  rw [j.push_prod]
  exact Paints.prod hx.determined h h' (j.push _)


variable [Division.Laws]

omit [R.Full] in
theorem left_pair {u : Label (A 0) Y} (h : A.Paints u) :
    OnPair i (u.cyl _) := by
  intro E he
  apply Boxing.Test.projects (i := i) (f := fun W _ => A.proj u E W ⊗ₐ aid _) _ hx he
  have k := integral_proj h
  constructor
  · intro _ _ _ _ a b
    rw [tMap_seq_tMap, tMap_seq_tMap, (h.projects he).nat.univ a]
    simp
  · rw [← project_zero h he, ← k.project_cyl _ he]
    exact test_sq i (k.cyl _) he

omit [R.Full] in
theorem right_pair {u : Label (B 0) Y} (h : B.Paints u) :
    OnPair i (u.lcyl _) := by
  intro E he
  apply Boxing.Test.projects (i := i) (f := fun _ W => aid _ ⊗ₐ B.proj u E W) _ hx he
  have k := integral_proj h
  constructor
  · intro _ _ _ _ a b
    rw [tMap_seq_tMap, tMap_seq_tMap, (h.projects he).nat.univ b]
    simp
  · rw [← project_zero h he, ← k.project_lcyl _ he]
    exact test_sq i (k.lcyl _) he

theorem paint_pair [StandardBorelSpace Y] [StandardBorelSpace Y']
    {u : Label (A 0) Y} {v : Label (B 0) Y'}
    (h : A.Paints u) (h' : B.Paints v) : OnPair i (u.pair v) :=
  prod_pair i hx (left_pair i hx h) (right_pair i hx h') (Meter.joint_cyl_lcyl ..)

end


variable {P : R.B} {F : FramedList P d Y} {F' : FramedList P d' Y'}
  {r : Label (P ⊗ₒ P) G}

open Diagram in
theorem edge_pair [PencilExtension.{0}] [Division.Laws]
    (i : Boxing F.full F'.full X) (hx : s.Family Set.univ X) (k : Integral r) :
    OnPair i (edge24 r (F.A 0) (F'.A 0)) := by
  intro E he
  apply Boxing.Test.projects (i := i)
    (f := fun W V => act24 (project r E) (F.A W) (F'.A V)) _ hx he
  constructor
  · intro W W' V V' a b
    let q := (F.A.map a ⊗ₐ aid P) ⊗ₐ (F'.A.map b ⊗ₐ aid P)
    change q ≫ₐ _ = _ ≫ₐ q
    unfold q act24 tInterchange
    strings
  · have e := test_sq i (k.edge (F.A 0) (F'.A 0)) he
    rw [k.project_edge _ _ he] at e
    exact e

variable [R.Full] [StandardBorelSpace Y] [StandardBorelSpace Y']

omit [Division] in
theorem Integral.project_pair {A B : R.B} {u : Label A Y} {v : Label B Y'}
    (h : Integral u) (h' : Integral v) {E E'} (he : MeasurableSet E) (he' : MeasurableSet E') :
    project (u.pair v) (E ×ˢ E') = project u E ⊗ₐ project v E' := by
  rw [Meter.pair, (h.cyl _).project_prod (h'.lcyl _) (Meter.joint_cyl_lcyl ..) he he',
    h.project_cyl _ he, h'.project_lcyl _ he', tMap_seq_tMap]
  simp


variable [Group G] [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]

/-- Common hypotheses for working with a pair of framed lists. -/
structure Thread (s : Scalar R) (r : Label (P ⊗ₒ P) G) (F : FramedList P d Y)
    (F' : FramedList P d' Y') : Prop where
  valid : s.Valid
  edge : WeakEdge r
  left : F.Valid s r
  right : F'.Valid s r

namespace Thread

variable (h : Thread s r F F')
include h

theorem joint : (F.m.pair F'.m).Joint (edge24 r (F.A 0) (F'.A 0)) :=
  Meter.Commute.joint (Meter.Commute.prod_left
    (EdgeComm.left h.left.comm (integral_proj h.left.paints) h.edge.integral _)
    (EdgeComm.right h.right.comm (integral_proj h.right.paints) h.edge _)
    (Meter.joint_cyl_lcyl ..))

variable [PencilExtension.{0}] [Division.Laws]

theorem paints (hx : s.Horizontal X) (i : TensorSplit F.full F'.full X) :
    OnPair i (F.weave F' r) :=
  let k := hx.family h.valid
  prod_pair i k (paint_pair i k h.left.paints h.right.paints)
    (edge_pair i k h.edge.integral) h.joint

omit [R.Full] [StandardBorelSpace Y] [StandardBorelSpace Y']
    [MeasurableInv G] [StandardBorelSpace G] in
theorem exists_split :
    ∃ X, s.Horizontal X ∧ Nonempty (TensorSplit F.full F'.full X) :=
  let k := h.left.full h.valid h.edge
  let k' := h.right.full h.valid h.edge
  ⟨_, k.cross h.valid k', ⟨(k.product_cross h.valid k').splitting⟩⟩

theorem integral : Integral (F.weave F' r) :=
  let ⟨_, hx, ⟨i⟩⟩ := h.exists_split
  integral_pair i (h.paints hx i)


theorem project_rect {A B C} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) :
    project (F.weave F' r) ((A ×ˢ B) ×ˢ C) =
      project F.m A ⊗ₐ project F'.m B ≫ₐ act24 (project r C) _ _ := by
  obtain ⟨_, hx, ⟨i⟩⟩ := h.exists_split
  have k := integral_pair i (paint_pair i (hx.family h.valid) h.left.paints h.right.paints)
  refine (k.project_prod (h.edge.integral.edge _ _) h.joint (ha.prod hb) hc).trans ?_
  rw [(integral_proj h.left.paints).project_pair (integral_proj h.right.paints) ha hb,
    h.edge.integral.project_edge _ _ hc]

end Thread

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

end
end

/-!
# Price compatibility across box splittings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith _root_.MeasureTheory
open scoped Ac

attribute [local instance] rankCC

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} {P : R.B} {s : Scalar R}
  {Y Y' G : Type} [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace G]

open Diagram


theorem project_match {S : Arith} {A : Diagram d R.B} {B : Diagram d S.B}
    {m : Label (A 0) Y} {n : Label (B 0) Y'}
    {L : AF R.B S.B} (i : PostIso L A B) (p : A.Paints m) (hn : Integral n)
    {E U} (he : MeasurableSet E) (hu : MeasurableSet U)
    (eq : project n U = (i.iso 0).inv ≫ₐ L.map (project m E) ≫ₐ (i.iso 0).hom) :
    i.Match m n E U := by
  unfold PostIso.Match
  rw [hn.generic hu, ← AF.map_seq, ← AF.map_seq, eq, project_zero p he]
  simp

variable [PencilExtension.{0}] [Division.Laws]
  {X : Diagram (d ⊕ d') R.B}

section

variable {A : Diagram d R.B} {B : Diagram d' R.B}
  {Z : Diagram (d ⊕ d') R.B} (i : Boxing A B X) (j : Boxing A B Z)

open Set in
theorem split_compare (hx : s.Family univ X) (hz : s.Family univ Z) :
    ∃ k : PostIso (AF.id R.B) X Z,
      k.iso 0 = i.base.trans j.base.symm := by
  have h₁ : IsPencil s.target (joint univ univ) X := by rw [joint_univ]; exact hx.pencil
  have h₂ : IsPencil s.target (joint univ univ) Z := by rw [joint_univ]; exact hz.pencil
  obtain ⟨u, hu, eq⟩ := joint_full hx.effective .univ .univ h₁ h₂
    (fun _ hw _ hv => ((i.iso hw hv).trans (j.iso hw hv).symm).hom)
    (fun _ _ _ _ hw hw' hv hv' f g =>
      (i.fits hw hw' hv hv' f g).trans (j.fits hw hw' hv hv' f g).symm)

  have hi := completed_isIso hx.effective (IsDomain.univ.split .univ) h₁ h₂ hu (by
    rintro _ ⟨W,hw,V,hv,rfl⟩
    rw [eq W hw V hv]
    exact IsoA.hom_isIso _)
  change ∀ U ∈ joint univ univ, (u U).IsIso at hi
  rw [joint_univ] at hu hi
  refine ⟨⟨fun U => (hi U trivial).iso, fun f => hu trivial trivial f⟩, ?_⟩
  have eq' {W V U} (e : U = W.sum V) :
      u U = ((i.isoAt (mem_univ W) (mem_univ V) e).trans
        (j.isoAt (mem_univ W) (mem_univ V) e).symm).hom := by
    subst U
    simpa [Splitting.isoAt] using eq W trivial V trivial
  exact IsoA.ext (eq' _)


theorem price_compare [R.Full] {m : Label (A 0 ⊗ₒ B 0) Y}
    (hx : s.Family Set.univ X) (hz : s.Family Set.univ Z)
    (px : OnPair i m) (pz : OnPair j m)
    (x y) {E} (he : MeasurableSet E) :
    Z.price (m.iso j.base.symm) x y E = X.price (m.iso i.base.symm) x y E := by
  obtain ⟨k, eq⟩ := split_compare i j hx hz
  have hm := integral_pair i px
  have h : k.Match (m.iso i.base.symm) (m.iso j.base.symm) E E := by
    apply project_match k px (integral_proj pz) he he
    rw [eq, hm.project_iso _ he, hm.project_iso _ he]
    simp [Boxing.base, baseSplit]
  exact h.price_iso hx hz px pz he he x y

end


variable [R.Full]

open Set in
omit [Division.Laws] in
theorem price_extend {A : Diagram d R.B} (ha : s.Family Set.univ A)
    {m : Label (A 0) Y} (pm : A.Paints m)
    {x y} {μ : Measure Y} {f} (hf : Integrable f μ)
    {M : Set (Set Y)} (hπ : IsPiSystem M) (h1 : Set.univ ∈ M)
    (hgen : MeasurableSpace.generateFrom M = (inferInstance : MeasurableSpace Y))
    (h : ∀ E ∈ M, (A.price m x y E).re = ∫ a in E, f a ∂μ) :
    ∀ E, MeasurableSet E → (A.price m x y E).re = ∫ a in E, f a ∂μ := by
  refine MeasurableSpace.induction_on_inter hgen.symm hπ ?_ h ?_ ?_
  · simp [price]
  · intro E he eq
    apply add_left_cancel (a := (A.price m x y E).re)
    rw [← Complex.add_re, ← pm.price_union ha he he.compl disjoint_compl_right,
      union_compl_self, h _ h1, eq, integral_add_compl he hf, setIntegral_univ]
  · intro E hd hm eq
    refine (Complex.hasSum_re (pm.hasSum_price ha x y hm hd)).unique ?_
    simpa only [eq] using hasSum_integral_iUnion hm hd hf.integrableOn


variable [StandardBorelSpace Y] [StandardBorelSpace Y']
  [Group G] [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
  {F : FramedList P d Y} {F' : FramedList P d' Y'}
  {r : Label (P ⊗ₒ P) G}

namespace Thread

variable (h : Thread s r F F')
include h

theorem price (hx : s.Horizontal X) (i : TensorSplit F.full F'.full X) (x y)
    {E} (he : MeasurableSet E) :
    F.crossPrice s F' r x y E = X.price ((F.weave F' r).iso (baseSplit i).symm) x y E := by
  have k := h.left.full h.valid h.edge
  have k' := h.right.full h.valid h.edge
  have b := k.product_cross h.valid k'
  have hz := k.cross h.valid k'
  unfold FramedList.crossPrice pairPrice
  dsimp only
  rw [dite_eq_left b]
  exact price_compare i b.splitting (hx.family h.valid) (hz.family h.valid)
    (h.paints hx _) (h.paints hz _) x y he


variable {Z Z' : Type} [MeasurableSpace Z] [MeasurableSpace Z']

/-- Read pair price through a woven label. -/
theorem price_read {m : Label (F.full 0 ⊗ₒ F'.full 0) Z} {f}
    (hf : (F.weave F' r).Read m f)
    (x y) {E} (he : MeasurableSet E) :
    pairPrice s F.full F'.full m x y E = F.crossPrice s F' r x y (f ⁻¹' E) := by
  have k := h.left.full h.valid h.edge
  have k' := h.right.full h.valid h.edge
  have b := k.product_cross h.valid k'
  have hz := k.cross h.valid k'
  unfold FramedList.crossPrice pairPrice
  dsimp only
  rw [dite_eq_left b, dite_eq_left b]
  rw [← hf.2, Meter.iso, Meter.push_map]
  exact (h.paints hz b.splitting).price_map hf.1 he (hz.family h.valid) x y

omit [Division.Laws] [PencilExtension.{0}] in
theorem read_map (f : Y → Z) (g : Y' → Z') (hf : Measurable f) (hg : Measurable g) :
    (F.weave F' r).Read ((F.map f hf).weave (F'.map g hg) r) (Prod.map (Prod.map f g) id) := by
  have j := Meter.joint_cyl_lcyl F.m F'.m
  exact ((h.joint.left.trans j.left).trans ((F.m.read_map f hf).push _)).prod
    ((h.joint.left.trans j.right).trans ((F'.m.read_map g hg).push _)) |>.prod h.joint.right

end Thread

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
