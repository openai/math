module

public import OAI.NumberTheory.Langlands.LMSStable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Trace.TraceClose
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Rebase
public import OAI.NumberTheory.Langlands.RepeatPull

/-!
# Graph incidence in metric systems

For P1's existence step extending coordinate action from integral graphs.
We will transfer not just graph points but algebraic relations between
them. We detect such relations via incidence under small (e.g. structural)
maps of direct sums.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LMS

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {A B D E : Row C}

variable (S : LMS C) (h : A.Same B) (f : Mor A.obj B.obj)

/-- The graph point is a shear of the horizontal axis. -/
def graphPoint (t : ℝ) : S h.sum :=
  S.act (.shear h f) (S.sum h (shift 0 t) 0)

/-- Completeness and faithfulness properties of graph points in an actual
system of scores on a measured category. -/
structure Graphical : Prop where
  detects {A B : Row C} (h : Row.Same A B) (f : Mor A.obj B.obj)
    (hs : S.Stable h (shift 0 1) f 0) : f = 0
  exists_graph {A B : Row C} (h : Row.Same A B) (x : S h.sum)
    (hs : x ⊔ S.sum h 0 (shift 0 1) = shift 0 1)
    (hi : x ⊓ S.sum h 0 (shift 0 1) = 0) :
    ∃ f, x = S.graphPoint h f 1
  iso {A : Row C} (f : Mor A.obj A.obj)
    (hs : S.graphPoint .rfl f 1 ⊔ S.sum .rfl (shift 0 1) 0 = shift 0 1) : f.IsIso

lemma graphPoint_zero_arrow (t : ℝ) :
    S.graphPoint h 0 t = S.sum h (shift 0 t) 0 := by
  rw [graphPoint, Row.Iso.shear_zero, act_refl]


lemma graphPoint_compl {t : ℝ} (ht : 0 ≤ t) :
    S.graphPoint h f t ⊔ S.sum h 0 (shift 0 t) = shift 0 t ∧
    S.graphPoint h f t ⊓ S.sum h 0 (shift 0 t) = 0 := by
  have hs := (S.stable_zero_zero h f).mono_right (le_shift _ ht)
  rw [graphPoint, ← hs.eqn, ← act_sup, ← act_inf, ← sum_sup, ← sum_inf,
    sup_eq_left.mpr (le_shift _ ht), sup_eq_right.mpr (le_shift _ ht),
    inf_eq_right.mpr (le_shift _ ht), inf_eq_left.mpr (le_shift _ ht)]
  simp [sum_shift, act_shift]

variable (k : D.Same E) (g : Mor D.obj E.obj)

/-- Algebraic incidence. -/
def Incident {C : Ac} {A B D E : C} (f : Mor A B) (g : Mor D E)
    (p : Mor (bip A B) (bip D E)) : Prop :=
  bip.lift (aid _) f ≫ₐ p ≫ₐ bip.fst ≫ₐ g =
    bip.lift (aid _) f ≫ₐ p ≫ₐ bip.snd


variable (p : Mor h.sum.obj k.sum.obj)

/-- Metric incidence of graphs reduces to a single stability check on
the lower-left block after conjugation by the two shears. -/
lemma stable_graphPoint_iff {t : ℝ} (ht : 0 ≤ t) (l : h.sum.Same k.sum) :
    S.Stable l (S.graphPoint h f t) p (S.graphPoint k g t) ↔
      S.Stable (h.left.trans (l.trans k.right.symm)) (shift 0 t)
        ((bip.lift (aid _) f ≫ₐ p ≫ₐ bip.snd) - (bip.lift (aid _) f ≫ₐ p ≫ₐ bip.fst ≫ₐ g)) 0 := by
  let q := (Row.Iso.shear h f).hom ≫ₐ p ≫ₐ (Row.Iso.shear k g).inv
  have hw : q ≫ₐ (Row.Iso.shear k g).hom = (Row.Iso.shear h f).hom ≫ₐ p := by simp [q]
  have he : bip.inl ≫ₐ q ≫ₐ bip.snd =
      (bip.lift (aid _) f ≫ₐ p ≫ₐ bip.snd) - (bip.lift (aid _) f ≫ₐ p ≫ₐ bip.fst ≫ₐ g) := by
    have hi : bip.inl ≫ₐ (bip.shear f).hom = bip.lift (aid _) f := by
      apply bip.ext_in <;> simp [Mor.add_seq]
    have hj : (bip.shear g).inv ≫ₐ bip.snd = bip.snd - bip.fst ≫ₐ g := by
      change (bip.shear (-g)).hom ≫ₐ bip.snd = _
      simp [sub_eq_add_neg]
    simp only [q, Row.Iso.shear, Mor.seq_assoc]
    rw [← Mor.seq_assoc, hi, hj, Mor.seq_sub, Mor.seq_sub]
  rw [graphPoint, graphPoint, stable_act_iff S l _ _ _ _ hw,
    stable_to_sum, stable_from_sum, stable_from_sum, he]
  refine (and_iff_right ⟨?_,?_⟩).trans (and_iff_left (S.stable_zero_zero ..))
  · exact (S.stable_zero_zero ..).shift t
  · exact (S.stable_zero_zero ..).mono_right (le_shift _ ht)

lemma stable_graphPoint {t : ℝ} (ht : 0 ≤ t) (l : h.sum.Same k.sum)
    (hp : Incident f g p) :
    S.Stable l (S.graphPoint h f t) p (S.graphPoint k g t) := by
  unfold Incident at hp
  rw [stable_graphPoint_iff _ _ _ _ _ _ ht, hp, sub_self]
  exact stable_zero ..

variable {S h f k g p} in
lemma Graphical.incident (hs : S.Graphical) {l : h.sum.Same k.sum}
    (hst : S.Stable l (S.graphPoint h f 1) p (S.graphPoint k g 1)) :
    Incident f g p := by
  rw [stable_graphPoint_iff _ _ _ _ _ _ zero_le_one] at hst
  exact (sub_eq_zero.mp (hs.detects _ _ hst)).symm

variable {S h} in
lemma Graphical.inj (hs : S.Graphical) :
    Function.Injective (fun f => S.graphPoint h f 1) := by
  intro f g he
  have hp := hs.incident (f := f) (g := g) (p := aid _) (l := Row.Same.refl h.sum)
    ((stable_aid ..).mpr he.le)
  change Incident f g (aid (bip _ _)) at hp
  unfold Incident at hp
  simpa using hp.symm

-- As in LMS.Stable.
private theorem shear_square {C D : Ac} (F : AF C D) {X Y} (f : Mor X Y) :
    F.map (bip.shear f).hom ≫ₐ (F.bipIso X Y).hom =
    (F.bipIso X Y).hom ≫ₐ (bip.shear (F.map f)).hom := by
  simp [bip.shear, AF.bipIso_lift, bip.seq_lift, Mor.seq_add]

lemma graphPoint_whisker_right (D : Row C) (t : ℝ) :
    S.act (.sumMul h D) (S.mul (S.graphPoint h f t) 0) =
      S.graphPoint (h.mul (.refl D)) (f ▷ₐ D.obj) t := by
  have he : ((Row.Iso.shear h f).mul (.refl D)).trans (.sumMul h D) =
      (Row.Iso.sumMul h D).trans (.shear _ (f ▷ₐ D.obj)) :=
    Row.Iso.ext (shear_square (tRight D.obj) f)
  rw [graphPoint, graphPoint, ← act_refl S (0 : S D), ← act_mul, ← act_trans, he,
      act_trans, act_sumMul, shift_mul, mul_zero_zero, mul_zero_zero]

lemma graphPoint_whisker_left (D : Row C) (t : ℝ) :
    S.act (.mulSum D h) (S.mul 0 (S.graphPoint h f t)) =
      S.graphPoint ((Row.Same.refl D).mul h) (D.obj ◁ₐ f) t := by
  have he : ((Row.Iso.refl D).mul (.shear h f)).trans (.mulSum D h) =
      (Row.Iso.mulSum D h).trans (.shear _ (D.obj ◁ₐ f)) :=
    Row.Iso.ext (shear_square (tLeft D.obj) f)
  rw [graphPoint, graphPoint, ← act_refl S (0 : S D), ← act_mul, ← act_trans, he,
      act_trans, act_mulSum, mul_shift, mul_zero_zero, mul_zero_zero]

end OAI.NumberTheory.Langlands.LMS
end
end

/-!
# Graph relations through a trace

The left side consists of a system for each step, with some
rows carrying arbitrary reference points (decoration). Allowed
arrows respect the row decorations, but there are more arrows in the
ambient category. For rows with zero decoration we want to transfer
graph points for all ambient arrows.

The right side is a graphical system. We do not assume the left
systems graphical.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Graph

open LMS Filter
open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {f : Fabric C} {S : LMS f.C} [DecorKit]

/-- Decorated row, stripped of decoration and of its tag as small. -/
abbrev bare (A : Row (decor S).C) : Row C :=
  f.drop ((decor S).drop A)

variable {A B : Row (decor S).C}

lemma bareSame (h : A.Same B) : (bare A).Same (bare B) :=
  f.same ((decor S).same h)

def bareIso (e : A.Iso B) : (bare A).Iso (bare B) :=
  f.dropIso ((decor S).dropIso e)

def bareMap (m : Mor A.obj B.obj) : Mor (bare A).obj (bare B).obj :=
  f.arrow ((decor S).arrow m)

/-- Zero decoration. -/
abbrev Clear (A : Row (decor S).C) : Prop := Decor.mark A = 0

lemma Clear.sum (ha : Clear A) (hb : Clear B) (h : A.Same B) : Clear h.sum := by
  change S.sum ((decor S).same h) (Decor.mark A) (Decor.mark B) = _
  rw [ha, hb, sum_zero_zero]

lemma Clear.one : Clear (1 : Row (decor S).C) := rfl

lemma Clear.mul (ha : Clear A) (hb : Clear B) : Clear (A * B) := by
  change S.mul (Decor.mark A) (Decor.mark B) = _
  rw [ha, hb, mul_zero_zero]

variable {F : RowFun (decor S).C D}

structure Pairing (F : RowFun (decor S).C D) (X : Step → LMS C) (Y : LMS D) where
  emb (i) : S.Embedding (f.pull (X i))
  tr : Trace (fun i => rebase (emb i)) (Y.pull F)
  graphic : Y.Graphical

variable {X : Step → LMS C} {Y : LMS D}

namespace Pairing
variable (P : Pairing F X Y)

/-- Express the trace using bare points on the left side and a frame
on the right. Written existentially on the right to use forward
transport lemmas. -/
def Match (a : F.Over A) (x : ∀ i, ℝ → X i (bare A)) (y : Y a.row) : Prop :=
  ∃ p, P.tr.gives (A := A) x p ∧ a.run Y p = y

set_option backward.isDefEq.respectTransparency.types false in
lemma scalar (a : F.Over A) (ha : Clear A) (r : ℝ) :
    P.Match a (fun _ t => shift 0 (t*r)) (shift 0 r) := by
  have hzero (i) : (0 : rebase (P.emb i) A) = (0 : X i (bare A)) := by
    change (P.emb i) (Decor.mark A) = _
    rw [ha, (P.emb i).map_zero]
    rfl
  refine ⟨shift 0 r, ?_, by rw [a.run_shift, a.run_zero]⟩
  convert P.tr.shift (P.tr.zero A) r using 1
  funext i t
  rw [hzero]
  rfl

lemma low (a : F.Over A) (ha : Clear A) :
    P.Match a (fun _ _ => 0) 0 := by
  simpa using P.scalar a ha 0

lemma high (a : F.Over A) (ha : Clear A) :
    P.Match a (fun _ t => shift 0 t) (shift 0 1) := by
  simpa using P.scalar a ha 1

namespace Match
variable {P} {a : F.Over A} {b : F.Over B}
  {x x' : ∀ i, ℝ → X i (bare A)} {y y' : Y a.row}
  {u : ∀ i, ℝ → X i (bare B)} {v : Y b.row}

lemma transfer (h : P.Match a x y) (h' : P.Match a x' y')
    (hx : ∀ᶠ z in P.tr.lim, x (.geo z.1) z.2 = x' (.geo z.1) z.2) :
    y = y' := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨p',hp',rfl⟩ := h'
  rw [(P.tr.adheres hp).eq_of_eventuallyEq (P.tr.adheres hp') hx]

lemma sup (h : P.Match a x y) (h' : P.Match a x' y') :
    P.Match a (fun i t => x i t ⊔ x' i t) (y ⊔ y') := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨p',hp',rfl⟩ := h'
  exact ⟨_, P.tr.sup hp hp', (a.run Y).map_sup ..⟩

lemma inf (h : P.Match a x y) (h' : P.Match a x' y') :
    P.Match a (fun i t => x i t ⊓ x' i t) (y ⊓ y') := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨p',hp',rfl⟩ := h'
  exact ⟨_, P.tr.inf hp hp', (a.run Y).map_inf ..⟩

lemma act (h : P.Match a x y) {e : A.Iso B} {g : a.row.Iso b.row} (sq : a.Square b e g) :
    P.Match b (fun i t => (X i).act (bareIso e) (x i t)) (Y.act g y) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨_, P.tr.act hp e, a.run_act Y b sq p⟩

lemma sum (h : P.Match a x y) (k : P.Match b u v) (s : A.Same B) :
    P.Match (a.sum b s) (fun i t => (X i).sum (bareSame s) (x i t) (u i t))
      (Y.sum (a.same b s) y v) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨_, P.tr.sum hp hq s, a.run_sum ..⟩

lemma mul (h : P.Match a x y) (k : P.Match b u v) :
    P.Match (a.mul b) (fun i t => (X i).mul (x i t) (u i t)) (Y.mul y v) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨_, P.tr.mul hp hq, a.run_mul ..⟩

lemma square_shear (s : A.Same B)
    {p : Mor A.obj B.obj} {q : Mor a.row.obj b.row.obj}
    (l : a.toFrame.Lifts b.toFrame p q) :
    (a.sum b s).Square (a.sum b s) (.shear s p) (.shear (a.same b s) q) :=
  (a.sum b s).square_of_lifts _ l.shear

lemma stable (h : P.Match a x y) (k : P.Match b u v) (s : A.Same B)
    {p : Mor A.obj B.obj} {q : Mor a.row.obj b.row.obj}
    (l : a.toFrame.Lifts b.toFrame p q)
    (hp : ∀ᶠ z in P.tr.lim, (X (.geo z.1)).Stable (bareSame s)
      (x (.geo z.1) z.2) (bareMap p) (u (.geo z.1) z.2)) :
    Y.Stable (a.same b s) y q v := by
  have hs := h.sum k s
  exact (hs.act (square_shear s l)).transfer hs hp

end Match

def GraphRel (a : F.Over A) (b : F.Over B) (s : A.Same B)
    (p : Mor (bare A).obj (bare B).obj) (q : Mor a.row.obj b.row.obj) : Prop :=
  P.Match (a.sum b s) (fun i => (X i).graphPoint (bareSame s) p)
    (Y.graphPoint (a.same b s) q 1)

def AllGraphs : Prop :=
  ∀ {A B} (a : F.Over A) (b : F.Over B) (s : A.Same B),
    Clear A → Clear B → ∀ p, ∃ q, P.GraphRel a b s p q

lemma allGraphs_of_traced
    (h : ∀ {A B} (s : Row.Same A B), Clear A → Clear B → ∀ p,
      ∃ x, P.tr.gives (A := s.sum) (fun i => (X i).graphPoint (bareSame s) p) x) :
    P.AllGraphs := by
  intro A B a b s ha hb p
  obtain ⟨x,hx⟩ := h s ha hb p
  let y : Y (a.same b s).sum := (a.sum b s).run Y x
  have hy : P.Match (a.sum b s) (fun i => (X i).graphPoint (bareSame s) p) y :=
    ⟨x,hx,rfl⟩
  have hv := (P.low a ha).sum (P.high b hb) s
  obtain ⟨q,hq⟩ := P.graphic.exists_graph (a.same b s) y
    ((hy.sup hv).transfer (P.high _ (ha.sum hb s)) <| P.tr.pos.mono fun _ hz =>
      (graphPoint_compl _ _ _ hz.le).1)
    ((hy.inf hv).transfer (P.low _ (ha.sum hb s)) <| P.tr.pos.mono fun _ hz =>
      (graphPoint_compl _ _ _ hz.le).2)
  exact ⟨q,x,hx,hq⟩

lemma graphRel_of_lifts {a : F.Over A} {b : F.Over B} {s : A.Same B}
    (ha : Clear A) (hb : Clear B)
    {p : Mor A.obj B.obj} {q : Mor a.row.obj b.row.obj}
    (l : a.toFrame.Lifts b.toFrame p q) :
    P.GraphRel a b s (bareMap p) q :=
  ((P.high a ha).sum (P.low b hb) s).act (Match.square_shear s l)

variable {P} {a : F.Over A} {b : F.Over B} {s : A.Same B}
  {p p' : Mor (bare A).obj (bare B).obj} {q q' : Mor a.row.obj b.row.obj}

lemma graph_eq {x y : Y (a.same b s).sum}
    (h : P.Match (a.sum b s) (fun i => (X i).graphPoint (bareSame s) p) x)
    (k : P.Match (a.sum b s) (fun i => (X i).graphPoint (bareSame s) p) y) :
    x = y := h.transfer k (Eventually.of_forall fun _ => rfl)

lemma GraphRel.unique (h : P.GraphRel a b s p q) (k : P.GraphRel a b s p q') :
    q = q' := P.graphic.inj (graph_eq h k)

/-- Transfer algebraic incidence under small (lifted) maps. -/
lemma GraphRel.incident {A' B' : Row (decor S).C} {s' : A'.Same B'}
    {a' : F.Over A'} {b' : F.Over B'}
    {p' : Mor (bare A').obj (bare B').obj} {q' : Mor a'.row.obj b'.row.obj}
    (h : P.GraphRel a b s p q) (h' : P.GraphRel a' b' s' p' q')
    (hs : A.Same A')
    {u : Mor (bip A.obj B.obj) (bip A'.obj B'.obj)}
    {v : Mor (bip a.row.obj b.row.obj) (bip a'.row.obj b'.row.obj)}
    (l : (a.toFrame.sum b.toFrame).Lifts (a'.toFrame.sum b'.toFrame) u v)
    (hu : Incident p p' (bareMap (A := s.sum) (B := s'.sum) u)) :
    Incident q q' v :=
  let hs' := s.left.symm.trans (hs.trans s'.left)
  P.graphic.incident (Match.stable h h' hs' l <| P.tr.pos.mono fun _ hz =>
    stable_graphPoint _ _ _ _ _ _ hz.le _ hu)

lemma GraphRel.whisker_right (h : P.GraphRel a b s p q)
    {Z : Row (decor S).C} (z : F.Over Z) (hz : Clear Z) :
    P.GraphRel (a.mul z) (b.mul z) (s.mul (.refl Z))
      (p ▷ₐ (bare Z).obj) (q ▷ₐ z.row.obj) := by
  have h' := (Match.mul h (P.low z hz)).act (a.square_sumMul b z s)
  rw [graphPoint_whisker_right] at h'
  unfold GraphRel
  convert h' using 1
  funext i t
  exact (graphPoint_whisker_right ..).symm

lemma GraphRel.whisker_left (h : P.GraphRel a b s p q)
    {Z : Row (decor S).C} (z : F.Over Z) (hz : Clear Z) :
    P.GraphRel (z.mul a) (z.mul b) ((Row.Same.refl Z).mul s)
      ((bare Z).obj ◁ₐ p) (z.row.obj ◁ₐ q) := by
  have h' := (Match.mul (P.low z hz) h).act (z.square_mulSum a b s)
  rw [graphPoint_whisker_left] at h'
  unfold GraphRel
  convert h' using 1
  funext i t
  exact (graphPoint_whisker_left ..).symm

end Pairing
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Graph
end
end

/-!
# Transferring algebraic operations on arrows via graph incidence

For P1 existence. We use a graph relation transferring the incidence
of one graph with another under structural maps. Provided all arrows
have images, this suffices to transfer addition and composition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Graph.Pairing

open LMS
open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {f : Fabric C} {S : LMS f.C} [DecorKit] {F : RowFun (decor S).C D}
  {X : Step → LMS C} {Y : LMS D} {P : Pairing F X Y}
  {A B B' : Row (decor S).C}
  {a : F.Over A} {b : F.Over B} {b' : F.Over B'}
  {s : A.Same B} {s' : A.Same B'} {t : B.Same B'}
  {p : Mor (bare A).obj (bare B).obj} {q : Mor a.row.obj b.row.obj}
  {p' : Mor (bare A).obj (bare B').obj} {q' : Mor a.row.obj b'.row.obj}

omit [DecorKit] in
private lemma incident_post {C : Ac} {A B D : C}
    (p : Mor A B) (p' : Mor A D) (u : Mor B D) :
    Incident p p' (bip.map (aid _) u) ↔ p ≫ₐ u = p' := by
  simp [Incident, eq_comm]

lemma GraphRel.post
    (h : P.GraphRel a b s p q) (h' : P.GraphRel a b' s' p' q')
    {u : Mor B.obj B'.obj} {v : Mor b.row.obj b'.row.obj}
    (l : b.toFrame.Lifts b'.toFrame u v) (hp : p ≫ₐ bareMap u = p') :
    q ≫ₐ v = q' :=
  (incident_post ..).mp <| h.incident h' .rfl (a.toFrame.lifts_aid.sum l)
    ((incident_post ..).mpr hp)

lemma GraphRel.pair (hall : P.AllGraphs) (ha : Clear A) (hb : Clear B) (hb' : Clear B')
    (h : P.GraphRel a b s p q) (h' : P.GraphRel a b' s' p' q') :
    P.GraphRel a (b.sum b' (s.symm.trans s')) (s.trans (s.symm.trans s').left)
      (bip.lift p p') (bip.lift q q') := by
  let t := s.symm.trans s'
  obtain ⟨z,hz⟩ := hall a (b.sum b' t) (s.trans t.left) ha (hb.sum hb' t) (bip.lift p p')
  have hz1 := hz.post h (b.toFrame.lifts_fst b'.toFrame) (bip.lift_fst ..)
  have hz2 := hz.post h' (b.toFrame.lifts_snd b'.toFrame) (bip.lift_snd ..)
  have he : z = bip.lift q q' :=
    bip.ext_in (hz1.trans (bip.lift_fst ..).symm) (hz2.trans (bip.lift_snd ..).symm)
  exact he ▸ hz

omit [DecorKit] in
private lemma lift_add {C : Ac} {A B : C} (p p' : Mor A B) :
    bip.lift p p' ≫ₐ (bip.fst + bip.snd) = p + p' := by simp [Mor.seq_add]

lemma GraphRel.add (hall : P.AllGraphs) (ha : Clear A) (hb : Clear B)
    {p' q'} (h : P.GraphRel a b s p q) (h' : P.GraphRel a b s p' q') :
    P.GraphRel a b s (p + p') (q + q') := by
  obtain ⟨z,hz⟩ := hall a b s ha hb (p + p')
  let l := (b.toFrame.lifts_fst b.toFrame).add (b.toFrame.lifts_snd b.toFrame)
  have he : q + q' = z :=
    (lift_add ..).symm.trans ((h.pair hall ha hb hb h').post hz l (lift_add ..))
  exact he.symm ▸ hz

omit [DecorKit] in
private lemma incident_pair {C : Ac} {A B D : C}
    (p : Mor A B) (p' : Mor A D) (u : Mor B D) :
    Incident (bip.lift p p') u bip.snd ↔ p ≫ₐ u = p' := by
  simp [Incident]

lemma GraphRel.seq (hall : P.AllGraphs) (ha : Clear A) (hb : Clear B) (hb' : Clear B')
    {u v} (h : P.GraphRel a b s p q) (k : P.GraphRel b b' t u v) :
    P.GraphRel a b' (s.trans t) (p ≫ₐ u) (q ≫ₐ v) := by
  obtain ⟨z,hz⟩ := hall a b' (s.trans t) ha hb' (p ≫ₐ u)
  have he : q ≫ₐ v = z :=
    (incident_pair ..).mp <|
      (h.pair hall ha hb hb' hz).incident k s
        (a.toFrame.lifts_snd (b.toFrame.sum b'.toFrame))
        ((incident_pair ..).mpr rfl)
  exact he.symm ▸ hz

lemma GraphRel.tensor (hall : P.AllGraphs) (ha : Clear A) (hb : Clear B)
    {A' : Row (decor S).C} (ha' : Clear A') (hb' : Clear B')
    {a' : F.Over A'} {k : A'.Same B'}
    {u v} (h : P.GraphRel a b s p q) (k' : P.GraphRel a' b' k u v) :
    P.GraphRel (a.mul a') (b.mul b') (s.mul k) (p ⊗ₐ u) (q ⊗ₐ v) := by
  erw [← wr_seq_wl, ← wr_seq_wl q]
  exact (h.whisker_right a' ha').seq hall (ha.mul ha') (hb.mul ha') (hb.mul hb')
    (k'.whisker_left b hb)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Graph.Pairing
end
end
