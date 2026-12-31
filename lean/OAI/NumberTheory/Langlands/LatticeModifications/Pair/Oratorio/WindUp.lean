module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Key.LowKey
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Playing a song

Starting with component requests, widen; adjoin; read. Sensor
accounting with the same masks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio

open Gauge
open scoped Ac

variable {I : Type} {g : Gauge I} {v : I → Venue} {s t : Format}
  [Serre.Available.{0}] {x : Orchestra g v s} {y : Orchestra g v t}

namespace Symphony

variable (q : Symphony y)

abbrev spool : house v := Ac.piObj (fun i => (q.run i).p.cut.obj)

abbrev inc : Mor q.spool q.prog.wire :=
  Ac.piMor (fun i => (q.run i).p.cut.incl)

lemma range : q.inc.range = q.prog.cut := rfl


variable {a : house v} (f : Key x (y.L.wire t.box ⊗ₒ a))

abbrev insert : Key x (q.prog.bat ⊗ₒ y.L.wire t.box ⊗ₒ a) :=
  ⟨f.tgt,fun i => ((x.p i).insert _ _ (q.sound i).battery).hom ≫ₐ f.map i⟩

lemma insert_arrow :
    (q.insert f).arrow = (x.insert _ _ q.battery).hom ≫ₐ f.arrow :=
  Air.arrow_seq _ (x.root _) f.tgt _ _

abbrev wide : Key x (q.prog.wire ⊗ₒ a) :=
  (q.insert f).pre (tAssoc _ _ _).hom


lemma presents [BUP.Law] {U} (hf : f.Presents U) :
    (q.wide f).Presents (fun j => q.prog.extendSecond (U j)) := by
  unfold Key.Presents wide
  rw [Key.pre_arrow, q.insert_arrow]
  exact x.good.change (tAssoc _ _ _) (x.amplify q.battery hf)

end Symphony


/-- Component requests, ready for playback. -/
structure WindUp (d : Song x y) (q : Symphony y) where
  r (i : I) : (d.pad i).Req
  fits (i) : (d.pad i).Partial (r i) (d.e i)
  ready : d.right q

namespace Song

variable (d : Song x y) (q : Symphony y)

abbrev column : x.L.Mask (y.L.wire t.box ⊗ₒ d.reg) := fun j => d.U j t.box

abbrev uncut : x.L.Mask (q.prog.wire ⊗ₒ d.reg) :=
  fun j => q.prog.extendSecond (d.column j)

abbrev second : x.L.Mask (q.prog.wire ⊗ₒ d.reg) :=
  fun j => q.prog.second (d.column j)

abbrev wind : Mor (q.spool ⊗ₒ d.reg) (q.prog.wire ⊗ₒ d.reg) :=
  q.inc ▷ₐ d.reg

lemma uncut_coords (j) : Coords (d.uncut q j)
    (fun i => (q.run i).p.extendSecond ((d.pad i).masks j t.box)) :=
  (d.coords j t.box).extendSecond _

lemma second_coords (j) : Coords (d.second q j)
    (fun i => (q.run i).p.second ((d.pad i).masks j t.box)) :=
  (d.coords j t.box).second _

lemma wind_sup (j) :
    d.second q j = d.uncut q j ⊔ (x.L.wire j ◁ₐ d.wind q).range := by
  unfold wind
  rw [← left_range,← right_range,q.range]
  rfl

end Song

namespace WindUp

variable {d : Song x y} {q : Symphony y} (w : WindUp d q)

abbrev key : Key x (y.L.wire t.box ⊗ₒ d.reg) :=
  highKey w.r (fun i => (w.fits i).pos)

abbrev wide := q.wide w.key

/-- This is componentwise `Request.play`. -/
abbrev play := w.wide.pre (d.wind q)

variable [BUP.Law]

lemma input : w.key.Presents d.column :=
  w.key.presents (fun j => d.coords j t.box) w.fits d.small

lemma presents : w.wide.Presents (d.uncut q) :=
  q.presents w.key w.input

theorem post : w.wide.Post (d.wind q) (d.second q) :=
  w.wide.adjoin (d.wind q) w.presents (d.wind_sup q) (fun r =>
    q.valid.exact_second y.good (x.L.edge r) (fun n k => d.U (s.atTerm r n) k)
      (fun _ => d.rev _) (fun _ => d.other w.ready _) (fun k => x.good.tests (d.pos k) r))

lemma cleared : w.play.Cleared := w.post.cleared


theorem playback {p : Symphony x} (h : d.left p) :
    g.bar (fun i => |p.χ i (w.play.low.1 i) -
      (d.pad i).read (p.run i) (q.run i)|) = 0 := by
  obtain ⟨k,hk⟩ := w.play.reading
  rw [bar_abs,abs_eq_zero,bar_sub,sub_eq_zero,← p.val_air,← d.read]
  exact p.valid.read q.prog q.battery d.column (d.cert h t.box) (w.post.presents hk)


theorem sensor (z : Key x (q.prog.wire ⊗ₒ d.reg))
    (hz : ∀ i, (d.pad i).Sensor (q.run i).p (z.req i) (d.e i))
    {χ M} (b : Bound x.P χ M) :
    z.Clears ∧ (z.pre (d.wind q)).Clears ∧
      g.bar (fun i => |χ i (w.play.low.1 i) -
        (d.pad i).sensor (q.run i).p (z.req i) (χ i)|) = 0 :=
  w.wide.sensor (d.wind q) w.presents w.cleared z (z.pos (fun i => (hz i).pos))
    (fun j => (z.ker j (d.uncut_coords q j)).mpr
      (g.squeeze (fun _ => (len _).sbDist_nonneg _ _) (fun i => (hz i).mask j) d.small)) b


lemma size :
    g.cost _ (x.G.eval s.box w.key.tgt.obj) =
      g.bar (fun i => (d.pad i).size) := by
  erw [← (g.cost _).rk_epic (w.input.epic s.box), Length.rk_eq_quot_ker,w.input.ker]
  exact ((g.cost _).isIso (x.good.exact.rightExact.quotComp_isIso _)).trans
    ((x.scale _).trans (g.quot (d.coords s.box t.box)))

theorem mass :
    g.bar (fun i => (x.P i).mass (w.play.low.1 i) - (d.pad i).size) ≤ 0 := by
  obtain ⟨k,hk⟩ := w.play.reading
  rw [bar_sub,sub_nonpos,← w.size,← w.play.low.mass]
  refine (x.sound.mass w.cleared.low).trans ?_
  exact (mul_le_of_le_one_left ((g.cost _).nonneg _) (by norm_num)).trans
    ((g.cost _).epic_le ((w.cleared.coker hk).epic s.box))

end WindUp
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio
