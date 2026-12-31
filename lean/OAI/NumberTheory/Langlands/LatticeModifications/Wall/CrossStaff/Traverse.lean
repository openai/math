module

public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.Cup.Atom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bare
import OAI.NumberTheory.Langlands.AG.GD.TilePort

/-!
# Traversal rules for all nominal degrees (`CrossStaff`)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CrossStaff

open AG Space _root_.CategoryTheory GD Cup

variable {R : Roster} {S : Shape R} {l : ℕ} {X : Space R.k}

/-- Site for traversal by invariant closed and section cuts. -/
structure Site (n : ℤ) (H : GD X) (f : X ⟶ S.atlas l) : Prop
    extends Cup.Stage (S.gd l) H f where
  dim : DimLE X n
  tiled : H.Tiled
  base : H.TileBase

/-- A closed sub-site over support T, inheriting actor action. -/
structure Subsite {Y : Space R.k} {H : GD X} {I : GD Y} (f : X ⟶ S.atlas l)
    (n : ℤ) (T : Set X.Pt) {i : Y ⟶ X} (j : Map I H i) : Prop
    extends Site n I (i ≫ f) where
  closed : ClosedImm i
  range : Set.range (ptMap i) = T
  over : j.Cart

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

/-- Every traversal step is enabled:
split cycle at generic points; on irreducible, span classes by strokes;
cut along stroke. -/
structure Passage (n : ℤ) (H : GD X) (f : X ⟶ S.atlas l) : Prop where
  tops (x : X.Pt) : x ∈ Atom.tops X n ↔ HasDim x n
  component (x : X.Pt) (hx : HasDim x n) :
    Subsite f n (closure {x}) (Atom.map H x) ∧ Whole (Atom.obj x) n
  split (z : ECy X n) :
    ∃ w : ∀ x : X.Pt, ECy (Atom.obj x) n, ∑ x ∈ Atom.tops X n, ECy.push (Atom.inc x) (w x) = z
  span : Whole X n → ∀ x : H.lineR,
    x ∈ Submodule.span ℝ {x | ∃ D : Stroke H, D.cl = x ∧ Dense D.zerosᶜ}
  zeros (D : Stroke H) (hd : Dense D.zerosᶜ) :
    Subsite f (n - 1) D.zeros (Cup.redMap H D.zeros)

/-- Traversal rules for charges (already symmetric multilinear). -/
structure Rules (v : Values (S.atlas l)) (n : ℤ) (H : GD X) (f : X ⟶ S.atlas l) : Prop where
  push {Y : Space R.k} {I : GD Y} {i : Y ⟶ X} (j : Map I H i) {T : Set X.Pt} :
    Subsite f n T j → ∀ (ls : List H.lineR) (z : ECy Y n),
      v.app H f ls (ECy.push i z) =
        v.app I (i ≫ f) (ls.map (linePull j)) z
  cut {Y : Space R.k} {I : GD Y} {i : Y ⟶ X} (j : Map I H i) (D : Stroke H) :
    Subsite f (n - 1) D.zeros j → ∀ (ls : List H.lineR) (z : ECy X n),
      v.app H f (D.cl :: ls) z =
        v.app I (i ≫ f) (ls.map (linePull j)) (ECy.cap (eulerAt D.s i) (n - 1) z)

abbrev OnSites
    (P : ∀ {X : Space R.k}, ℤ → GD X → (X ⟶ S.atlas l) → Prop) :=
  ∀ ⦃X : Space R.k⦄ ⦃n : ℤ⦄ ⦃H : GD X⦄ ⦃f : X ⟶ S.atlas l⦄, Site n H f → P n H f

abbrev Agree (v w : Values (S.atlas l)) (n : ℤ) (H : GD X) (f : X ⟶ S.atlas l) :=
  ∀ (ls : List H.lineR), n = S.overhead l + ls.length →
    ∀ z : ECy X n, v.app H f ls z = w.app H f ls z

def Determines (S : Shape R) (l : ℕ) : Prop :=
  ∀ (v w : Values (S.atlas l)), OnSites (Rules v) → OnSites (Rules w) →
    (∀ {X : Space R.k} {H : GD X} {f : X ⟶ S.atlas l},
      Site (S.overhead l) H f → Whole X (S.overhead l) →
        ∀ z : ECy X (S.overhead l), v.app H f [] z = w.app H f [] z) →
    OnSites (Agree v w)

variable [Good (pt R.k)]

/-- Traversal of all nominal degrees on tiled stages. In particular at valid
piers: pier.nominal = traversal value normalized by factorial. -/
structure Traverse (S : Shape R) (l : ℕ) : Prop where
  passage : OnSites (S := S) (l := l) Passage
  rules : OnSites (Rules (S.rawDegree l).cup)
  determines : Determines S l
  pier {P : Payload R.k} (Y : P.Pier S l) :
    P.Valid → Y.Valid → Y.gd.Tiled → Y.gd.TileBase →
    Site (S.overhead l + ((S.dim + P.dim : ℕ) : ℤ)) Y.gd Y.base

omit [Good (pt R.k)] in
/-- Traversal rules uniquely determine the needed charges from the leaf values. -/
lemma determines (p : OnSites (S := S) (l := l) Passage) :
    Determines S l := by
  intro v w hv hw he
  suffices h : ∀ m : ℕ, OnSites (S := S) (l := l) fun n H f =>
      n = S.overhead l + m → Agree v w n H f by
    intro X n H f s ls hl
    exact h ls.length s hl ls hl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  suffices h : OnSites (S := S) (l := l) fun {X} n H f =>
      n = S.overhead l + m → Whole X n → Agree v w n H f by
    intro X n H f s hn ls hl z
    obtain ⟨zs, hz⟩ := (p s).split z
    rw [← hz, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨su, wh⟩ := (p s).component x (((p s).tops _).mp hx)
    rw [(hv s).push _ su, (hw s).push _ su]
    exact h su.toSite hn wh _ (by rw [List.length_map]; exact hl) _
  intro X n H f s hn whole ls hl z
  cases ls with
  | nil =>
    have e : n = S.overhead l := by simpa using hl
    cases e
    exact he s whole _
  | cons x ls =>
    rw [List.length_cons] at hl
    induction (p s).span whole x using Submodule.span_induction with
    | zero => rw [v.zero, w.zero]
    | add _ _ _ _ a b => rw [v.add, w.add, a, b]
    | smul _ _ _ a => rw [v.smul, w.smul, a]
    | mem x hx =>
      obtain ⟨D, rfl, hd⟩ := hx
      have su := (p s).zeros D hd
      rw [(hv s).cut _ D su, (hw s).cut _ D su]
      exact ih ls.length (by omega) su.toSite (by omega) _
        (by rw [List.length_map]; omega) _

variable [ChartedAPI R.k]
    {n : ℤ} {H : GD X} {f : X ⟶ S.atlas l}

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)] in
private lemma Site.sub (s : Site n H f) (T : Set X.Pt) (hc : IsClosed T)
    (ho : Cart (Cup.redMap H T)) {m} (hd : DimLE (X.red T).space m) :
    Subsite f m T (Cup.redMap H T) where
  toStage := by
    refine Cup.Stage.comp ?_ s.toStage
    exact ⟨s.charted.red hc.isLocallyClosed, s.charted.red_proper hc, _, ho⟩
  dim := hd
  tiled := s.tiled.closed _ ho (s.charted.red_closed hc)
  base := s.base.pull _ ho (s.charted.red hc.isLocallyClosed)
  closed := s.charted.red_closed hc
  range := range_red T
  over := ho

variable [TileAPI R.k]

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)] in
private lemma Site.port (s : Site n H f) (x : H.lineR) : x ∈ port H := by
  rw [s.tiled.port_eq_top s.base]
  trivial

variable [S.WeightLaw] [NeZero l]

omit [ChartedAPI R.k] [TileAPI R.k] in
private lemma Site.fresh (s : Site n H f) : H.Fresh :=
  s.toStage.fresh (S.weight l).valid.fresh

omit [ChartedAPI R.k] in
private lemma passage [ChartDimAPI R.k] [ECyAPI R.k] (s : Site n H f) :
    Passage n H f where
  tops _ := Atom.mem_tops s.charted s.dim
  component x hx :=
    ⟨s.sub _ isClosed_closure (Atom.cart s.charted s.dim s.fresh hx)
      (Atom.dim s.charted s.dim x), whole_red s.charted hx⟩
  split z := ⟨_, Atom.sum_parts s.charted s.dim z⟩
  span hw x := by
    obtain ⟨y, -, hd⟩ := hw
    refine Submodule.span_mono ?_ (port_span H s.charted y hd (s.port x))
    rintro z ⟨-, D, rfl, h⟩
    exact ⟨D, rfl, hd.mono (Set.singleton_subset_iff.mpr h)⟩
  zeros D hd := by
    have slim : Slim D.zeros (n - 1) :=
      .of_dense s.charted (by simpa using s.dim) D.closed hd
    exact s.sub _ D.closed (cart_red s.charted s.fresh.toAiry D.closed D.stable)
      (slim.dim_red s.charted D.closed)

variable [Cup.API R.k]

private lemma rules (s : Site n H f) : Rules (S.rawDegree l).cup n H f where
  push j _ su _ z :=
    (S.weight l).valid.laws.push s.toStage s.dim su.charted su.dim
      (.of_closedImm su.charted s.charted su.closed) j su.over
      (fun _ _ => s.port _) z
  cut j D su _ z :=
    (S.weight l).valid.laws.cut s.toStage s.dim su.charted su.dim (by omega)
      su.closed j su.over D su.range.ge (s.port _) (fun _ _ => s.port _) z

omit [ChartedAPI R.k] in
theorem traverse [ChartDimAPI R.k] [ECyAPI R.k] [PierAPI R] : Traverse S l where
  passage _ _ _ _ := passage
  rules _ _ _ _ := rules
  determines := determines (fun _ _ _ _ => passage)
  pier Y p y t b :=
    let h := PierAPI.facts y p
    ⟨⟨h.pqp.charted, h.proper, Y.actor, y.cart⟩, h.dim, t, b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CrossStaff
