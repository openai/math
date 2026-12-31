module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks

/-!
# Monitoring through a wider background

Check passages in a background, as follows: the reader observation
embeds into a background heart (such as a through-fog world);
it there has a subquotient presentation from the underlying evaluation,
compatibly with arrows. Once passages have a suitable closure property
the reader laws follow, and cube checks can be done in this background.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Cube
open scoped Ac

variable {I D : Type} {M : Machine I} (U : UFrame I)

/-- Closure needed from leases. -/
structure Passage.StableOn (a : Passage M D) (P : Sheet M.N D → Prop) : Prop where
  zero {p q} : P p → P q → a.pass false p q 0
  id {p} : P p → a.pass false p p (MX.id _ _)
  add {p q f g} : P p → P q → a.pass false p q f → a.pass false p q g →
    a.pass false p q (f+g)
  seq {p q u f g} : P p → P q → P u → a.pass false p q f → a.pass false q u g →
    a.pass false p u (f.seq g)
  kill {p q f} : P p → P q → a.pass true p q f → a.pass false p q f
  same {p q f g} : P p → P q → a.pass false p q f → f.Same U g → a.pass false p q g

/-- Unquotiented evaluation and cuts. -/
structure Screen (M : Machine I) (D : Type) (U : UFrame I) (C : Ac.{0}) [Abel C] where
  obj : Batch M.N → C
  map {p q} : MX M p q → Mor (obj p) (obj q)
  cut (p : Sheet M.N D) : Bool → Sb (obj p.box)
  zero {p q} : map (0 : MX M p q) = 0
  id {p} : map (MX.id M p) = aid _
  add {p q} (f g : MX M p q) : map (f+g) = map f + map g
  seq {p q u} (f : MX M p q) (g : MX M q u) : map (f.seq g) = map f ≫ₐ map g
  same {p q} {f g : MX M p q} : f.Same U g → map f = map g

variable {U} {C : Ac.{0}} [Abel C] {n : ℕ}

def Screen.clear (S : Screen M D U C) (X : Board M D n) :=
  LayerTest (fun v => S.obj (X.obj v).box) (fun _ _ e => S.map (X.map e.le))
    (fun v => S.cut (X.obj v) false) (fun v => S.cut (X.obj v) true)

/-- Ratio realization in a background. -/
structure Monitor (S : Screen M D U C) (r : Reader M D) (a : Passage M D)
    (P : Sheet M.N D → Prop) where
  stable : a.StableOn U P
  af : AF r.heart.C C
  exact : af.Exact
  faithful : af.Faithful
  sq {p} : P p → Sq (S.obj p.box) (af (r.obj p))
  hi {p} (hp : P p) : (sq hp).hi = S.cut p false
  lo {p} (hp : P p) : (sq hp).lo = S.cut p true
  square {p q f} (hp : P p) (hq : P q) : a.pass false p q f →
    (sq hp).Square (sq hq) (S.map f) (af.map (r.map p q f))
  kill {p q f} : P p → P q → a.pass true p q f → (S.map f).push (S.cut p false) ≤ S.cut q true

namespace Monitor

variable {S : Screen M D U C} {r : Reader M D} {a : Passage M D} {P : Sheet M.N D → Prop}
  (m : Monitor S r a P) {p q : Sheet M.N D}

include m

theorem map_zero (hp : P p) (hq : P q) :
    r.map p q 0 = 0 := by
  apply m.faithful
  apply (m.square hp hq (m.stable.zero hp hq)).unique
  rw [S.zero, m.af.map_zero]
  exact Sq.square_zero ..

theorem map_id (hp : P p) :
    r.map p p (MX.id _ _) = aid _ := by
  apply m.faithful
  apply (m.square hp hp (m.stable.id hp)).unique
  rw [S.id, m.af.map_aid]
  exact Sq.square_aid ..

theorem map_add (hp : P p) (hq : P q) {f g}
    (hf : a.pass false p q f) (hg : a.pass false p q g) :
    r.map p q (f+g) = r.map p q f + r.map p q g := by
  apply m.faithful
  apply (m.square hp hq (m.stable.add hp hq hf hg)).unique
  rw [S.add, m.af.map_add]
  exact (m.square hp hq hf).add (m.square hp hq hg)

theorem map_seq {u} (hp : P p) (hq : P q) (hu : P u) {f g}
    (hf : a.pass false p q f) (hg : a.pass false q u g) :
    r.map p u (f.seq g) = r.map p q f ≫ₐ r.map q u g := by
  apply m.faithful
  apply (m.square hp hu (m.stable.seq hp hq hu hf hg)).unique
  rw [S.seq, m.af.map_seq]
  exact (m.square hp hq hf).seq (m.square hq hu hg)

theorem map_same (hp : P p) (hq : P q) {f g}
    (hf : a.pass false p q f) (e : f.Same U g) :
    r.map p q f = r.map p q g := by
  apply m.faithful
  apply (m.square hp hq hf).unique
  rw [S.same e]
  exact m.square hp hq (m.stable.same hp hq hf e)

theorem eq_zero_iff (hp : P p) (hq : P q) {f} (hf : a.pass false p q f) :
    r.map p q f = 0 ↔ (S.map f).push (S.cut p false) ≤ S.cut q true := by
  rw [← m.hi hp, ← m.lo hq, Sq.hi, Sq.lo, ← (m.square hp hq hf).push_le_iff]
  constructor
  · intro h
    simp [h]
  · intro h
    apply m.faithful
    rw [m.af.map_zero]
    refine Mor.ext fun x => ?_
    simpa using h (Mor.mem_push.mpr ⟨x, by simp, rfl⟩)

theorem map_kill (hp : P p) (hq : P q) {f} (hf : a.pass true p q f) :
    r.map p q f = 0 :=
  (m.eq_zero_iff hp hq (m.stable.kill hp hq hf)).mpr (m.kill hp hq hf)

theorem clear_on (X : Board M D n) (Q : Vtx n → Prop)
    (h : ∀ v, Q v → P (X.obj v))
    (c : ∀ v w (e : Edge v w), Q v → Q w → a.pass false (X.obj v) (X.obj w) (X.map e.le))
    (k : ℕ) (t : ∀ v, k ≤ level v + 1 → level v ≤ k+1 → Q v) :
    r.Clear X k ↔ S.clear X k := by
  refine (LayerTest.af m.exact m.faithful (fun v => r.obj (X.obj v))
    (fun _ _ e => r.map _ _ (X.map e.le)) (fun _ => ⊤) (fun _ => ⊥) k).trans ?_
  simp only [AF.sub_top, AF.sub_bot]
  exact (LayerTest.square_on Q (fun v q => m.sq (h v q))
    (fun _ _ q q' e => m.square _ _ (c _ _ e q q'))
    (fun _ _ => m.hi _) (fun _ _ => m.lo _) k t).symm

theorem clear (X : Board M D n) (h : ∀ v, P (X.obj v)) (c : a.Cube X) (k : ℕ) :
    r.Clear X k ↔ S.clear X k :=
  m.clear_on X (fun _ => True) (fun _ _ => h _) (fun _ _ _ _ _ => c ..) k (by simp)

end Monitor

variable {ι : Type} {s : Station I} {b : Heading D ι} {S : Screen M D s.U C}
  {r : Reader M D} {a : Passage M D} {P : Sheet M.N D → Prop}

theorem Monitor.reads (m : Monitor S r a P) (h : ∀ {p}, Lit s b p → P p) :
    a.Reads r s b where
  zero _ _ p q := ⟨m.stable.zero (h p) (h q), m.map_zero (h p) (h q)⟩
  id _ p := ⟨m.stable.id (h p), m.map_id (h p)⟩
  add p q f g := ⟨m.stable.add (h p) (h q) f g, m.map_add (h p) (h q) f g⟩
  seq p q u f g := ⟨m.stable.seq (h p) (h q) (h u) f g, m.map_seq (h p) (h q) (h u) f g⟩
  same p q f e := ⟨m.stable.same (h p) (h q) f e, m.map_same (h p) (h q) f e⟩
  kill p q f := ⟨m.stable.kill (h p) (h q) f, m.map_kill (h p) (h q) f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
