module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Flight
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.HeatStep

/-!
# Weaving: loom for a story

The gate sketches here are certified still/driven by Star. The
middle gate is the sum of two (one per side); their pairings
vanish in every studio, allowing exact transport of sums.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Langlands

open Matrix Langlands.PageMatrix

private lemma halve {I W A R X : Type} [Ring R] [Fintype I] [Fintype W] [Fintype A]
    [DecidableEq W] [MetricSpace X] [Zero X] [CAT0Cone X]
    (P : SplitBook (Matrix I I R) X)
    {x : Matrix I W R} {m : Matrix W I R} (h : m * x = 1)
    (i j : A ↪ W) (ha : Apart i j)
    (hs : inc i * prj i + inc j * prj j = (1 : Matrix W W R)) :
    P.cpos x = coneAdd (P.cpos (x * inc i)) (P.cpos (x * inc j)) ∧
      pairing (P.cpos (x * inc i)) (P.cpos (x * inc j)) = 0 := by
  classical
  let e (k : A ↪ W) := (x * inc k) * (prj k * m)
  have prod (k l : A ↪ W) : (prj k * m) * (x * inc l) = prj k * inc l := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc m, h, Matrix.one_mul]
  have sp (k : A ↪ W) : (prj (R := R) k * m) * (x * inc (R := R) k) = 1 := by rw [prod, prj_inc]
  have pair (k l : A ↪ W) :
      e k * e l = ((x * inc (R := R) k) * (prj (R := R) k * inc (R := R) l)) *
        (prj (R := R) l * m) := by
    unfold e
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (x * _), prod]
  have idem (k : A ↪ W) : IsIdempotentElem (e k) := by
    rw [IsIdempotentElem, pair, prj_inc, Matrix.mul_one]
  have dis : e i * e j = 0 := by rw [pair, ha.prj_inc, Matrix.mul_zero, Matrix.zero_mul]
  have dis' : e j * e i = 0 := by rw [pair, ha.symm.prj_inc, Matrix.mul_zero, Matrix.zero_mul]
  have sum : x * m = e i + e j := by
    rw [← Matrix.one_mul m, ← hs, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc (inc i),
      Matrix.mul_assoc (inc j), ← Matrix.mul_assoc, ← Matrix.mul_assoc x (inc j)]
  rw [P.cpos_split h, P.cpos_split (sp i), P.cpos_split (sp j), sum]
  exact ⟨P.pos_add (idem i) (idem j) dis dis',
    (P.pos_transverse (idem j) (idem i).vreg dis').left⟩

namespace Canvas
variable (C : Canvas)

abbrev Part := C.Ax × C.Tags

def into (e : Bool) : C.Part ↪ C.Work :=
  ⟨fun x => ((e, x.1), x.2), fun _ _ h => congrArg (fun y => (y.1.2, y.2)) h⟩

private lemma split {R : Type} [Ring R] :
    inc (C.into false) * prj (C.into false) + inc (C.into true) * prj (C.into true) =
      (1 : Matrix C.Work C.Work R) := by
  have one (e : Bool)  :
      (inc (C.into false) * prj (C.into false) + inc (C.into true) * prj (C.into true) :
        Matrix C.Work C.Work R) * inc (C.into e) = inc (C.into e) := by
    have h : Apart (C.into false) (C.into true) := fun _ _ h => by cases h
    cases e <;> simp [Matrix.add_mul, Matrix.mul_assoc, h.prj_inc, h.symm.prj_inc]
  refine Matrix.ext fun x ⟨⟨e, a⟩, b⟩ => ?_
  specialize one e
  rw [mul_inc] at one
  exact congrArg (fun m => m x (a, b)) one

private def twin : (C.Tags ⊕ C.Work) ↪ C.I :=
  ⟨Sum.elim C.tag C.work1, by
    rintro (_ | _) (_ | _) h
    all_goals cases h <;> rfl⟩

end Canvas

namespace Bay.Story

variable {r : Run} {b : Bay r} (g : b.Story)

@[reducible]
def loom (s : Spool) (θ : r.Ship) (H : Harness r b.Mark) (G : r.Palette) :
    Loom r.C (b.Flags s) where
  R := g.R s
  book := g.book s θ
  f := H.f.map (g.post s).ev
  h := H.h.map (g.post s).ev
  g := r.C.varnish (fun e k => ((g.ink s).dye e).mapMatrix (G e k))

def half (G : r.Palette) (e : Bool) : b.Sketch :=
  g.dyeGraph ((r.C.into e).trans r.C.work1) ((r.C.out e).trans r.C.work2) e
    (Matrix.of fun (c, i) ((c', j), k) => if c = c' then -(G e k i j) else 0)

set_option backward.isDefEq.respectTransparency.types false in
lemma middle_split (s θ H G) :
    (g.loom s θ H G).middle =
      coneAdd (g.half G false s θ) (g.half G true s θ) ∧
      pairing (g.half G false s θ) (g.half G true s θ) = 0 := by
  let M : Matrix _ _ (g.R s) := -(g.loom s θ H G).g
  let x := graph r.C.work1 r.C.work2 M
  have key (e) : g.half G e s θ = (g.book s θ).cpos (x * inc (r.C.into e)) := by
    rw [half, dyeGraph]
    congr 1
    unfold x
    rw [graph, graph, Matrix.add_mul, inc_mul_inc, ← inc_mul_inc r.C.work2,
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    rw [mul_inc]
    refine Matrix.ext fun ⟨e', c, i⟩ ⟨⟨c', j⟩, k⟩ => ?_
    rw [Matrix.mul_apply]
    simp only [inc, submatrix_apply, id_eq, Canvas.out_apply, Matrix.one_apply,
      Prod.mk.injEq, map_apply, of_apply]
    unfold M
    rw [neg_apply, show (g.loom s θ H G).g = r.C.varnish (fun e k =>
      ((g.ink s).dye e).mapMatrix (G e k)) from rfl]
    by_cases he : e' = e
    · subst e'
      rw [Finset.sum_eq_single_of_mem (c, i) (Finset.mem_univ _)]
      · by_cases he : c = c' <;> simp [he, Canvas.into, Canvas.varnish]
      · intro x _ hx
        simp [Ne.symm hx]
    · simp [he, Canvas.into, Canvas.varnish]
  have ha : Apart r.C.work1 r.C.work2 := fun _ _ => nofun
  rw [key, key]
  exact halve _ (ha.prj_graph M) _ _ (fun _ _ h => by cases h) r.C.split

def firstGate (H : Harness r b.Mark) : b.Sketch :=
  fun s θ => (g.loom s θ H 0).first

def lastGate (H : Harness r b.Mark) : b.Sketch :=
  fun s θ => (g.loom s θ H 0).last

variable {g} {F : b.Fleet}

set_option backward.isDefEq.respectTransparency.types false in
lemma Star.firstGate (st : g.Star F.R F.K) (H) :
    Still F.R (g.firstGate H) := by
  let L : Matrix (r.C.Tags ⊕ r.C.Work) r.C.Tags (r.Dab b.Mark) :=
    Matrix.of fun
      | .inl i, j => if i = j then 1 else 0
      | .inr i, j => H.f i j
  have e : g.firstGate H = g.stampGraph r.C.auxTag r.C.twin L := by
    funext s θ
    rw [stampGraph, graph]
    have : inc r.C.twin * L.map (g.post s).ev =
        inc r.C.tag + inc r.C.work1 * (H.f.map (g.post s).ev) := by
      ext i j
      simp [mul_apply, Fintype.sum_sum_type, L, inc, (g.post s).ev_one,
        apply_ite (g.post s).ev]
      rfl
    rw [this]
    rfl
  rw [e]
  exact st.stamp _ _ (fun _ x => by cases x <;> exact nofun) L

lemma Star.lastGate (st : g.Star F.R F.K) (H) :
    Still F.R (g.lastGate H) := by
  have e : g.lastGate H = g.stampGraph r.C.work2 r.C.dst (-H.h) := by
    funext s θ
    rw [stampGraph, Matrix.map_neg]
    · rfl
    · exact _root_.map_neg _
  rw [e]
  exact st.stamp r.C.work2 r.C.dst (fun _ _ => nofun) _

private lemma half_driven (st : g.Star F.R F.K) (e : Bool)
    (p : Portal r)
    (L : ∀ i, p.X i → r.C.Tags → Matrix (Fin r.C.d) (Fin r.C.d) (Paint r.P.p (r.P.sheet e)))
    (hl : ∀ i j k a, Paint.Analytic (p.d i).T (fun y => L i y a j k))
    (G : p.Path → r.Palette)
    (hG : ∀ x a j k i, G x e a j k i = L i (x i) a j k) :
    Driven F.R F.K p.d (fun x => g.half (G x) e) := by
  let M i y : Matrix r.C.Ax r.C.Part _ :=
    Matrix.of fun (c, j) ((c', k), a) => if c = c' then -L i y a j k else 0
  have hm : ∀ i j k, Paint.Analytic (p.d i).T (fun y => M i y j k) := by
    rintro i ⟨c, j⟩ ⟨⟨c', k⟩, a⟩
    simp only [M, of_apply]
    split_ifs
    · exact (hl ..).neg
    · exact .const _
  convert st.dye ((r.C.into e).trans r.C.work1) ((r.C.out e).trans r.C.work2)
      (fun _ _ => nofun) e (fun _ => rfl) (fun _ => rfl) p.d M hm using 1
  funext x
  rw [half]
  congr 1
  refine Matrix.ext fun ⟨c, j⟩ ⟨⟨c', k⟩, a⟩ => funext fun i => ?_
  by_cases h : c = c' <;> simp [h, M, hG]

lemma Star.half (st : g.Star F.R F.K) (o : b.Outing) (e) :
    Driven F.R F.K o.p.d (fun x => g.half (o.p.palette x) e) :=
  half_driven st e o.p (fun i y k => o.p.color e k i y)
    (fun _ _ _ _ => o.valid.analytic ..) _ (fun _ _ _ _ _ => rfl)

private lemma half_still (st : g.Star F.R F.K) (p : Portal r) (G : r.Palette) (e) :
    Still F.R (g.half G e) :=
  (half_driven st e p (fun i _ k => Matrix.of fun a j => G e k a j i)
    (fun _ _ _ _ => .const _) (fun _ => G) (fun _ _ _ _ _ => rfl)).still p.c

variable [CutRepAPI]

lemma Star.grade (st : g.Star F.R F.K) (p : Portal r) {s t : Spool} {θ}
    (u : b.Resident s.width θ) (v : b.Resident t.width θ)
    (D : WidthDiv UFrame.omega s.width t.width)
    (H : Harness r b.Mark) (G : r.Palette) :
    Loom.Moves (Loom.GradeRel b.S D)
      (fun _ => g.loom s θ H G) (g.loom t θ H G) where
  first := (st.firstGate H).grades F.sound D u v
  last := (st.lastGate H).grades F.sound D u v
  plus i := (st.plus i).grades F.sound D u v
  minus i := (st.minus i).grades F.sound D u v
  middle := by
    unfold Loom.GradeRel
    rw [(g.middle_split s θ H G).1, (g.middle_split t θ H G).1]
    have h e := (half_still st p G e).grades F.sound D u v
    exact (h false).coneAdd (h true) (by
      rw [(g.middle_split s θ H G).2, (g.middle_split t θ H G).2])

variable (g)

abbrev fromLoom {o : b.Outing} (T : o.Flight) (H : Harness r b.Mark) (c : T.B.Path) :=
  g.loom o.src (T.ship c) H (o.p.palette (T.point c))

abbrev toLoom (o : b.Outing) (H : Harness r b.Mark) :=
  g.loom o.tgt o.target H (o.p.palette o.p.c)

variable {g}

lemma Star.fly (st : g.Star F.R F.K) (o : b.Outing)
    (extra : o.p.Path → b.Sketch) (h : Driven F.R F.K o.p.d extra) :
    ∃ T : o.Flight, T.Sends extra ∧ ∀ H, Loom.Moves (Loom.FlowRel T.flow)
      (g.fromLoom T H) (g.toLoom o H) := by
  let half (e : Bool) (x : o.p.Path) := g.half (o.p.palette x) e
  obtain ⟨T, hs, hd⟩ := o.fly (F := F) (fun e => Option.elim e extra half)
    (fun | none => h | some e => st.half o e)
  refine ⟨T, hd none, fun H => {
    first := hs _ (st.firstGate H)
    last := hs _ (st.lastGate H)
    plus i := hs _ (st.plus i)
    minus i := hs _ (st.minus i)
    middle := ?_
  }⟩
  simp_rw [fromLoom, toLoom, (g.middle_split _ _ H _).1]
  refine GradeSeq.Flow.Carries.coneAdd (hd (some false)) (hd (some true)) ?_
  intro c
  rw [(g.middle_split _ _ H _).2, (g.middle_split _ _ H _).2]

end Bay.Story

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
