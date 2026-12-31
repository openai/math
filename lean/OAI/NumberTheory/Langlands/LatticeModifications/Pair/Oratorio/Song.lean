module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Duplicate
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Families of pads and the copies estimate in fog
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio

open Gauge
open scoped Ac

variable {I : Type} {g : Gauge I} {v : I → Venue} {s t : Format}
  [Serre.Available.{0}]

structure Song (x : Orchestra g v s) (y : Orchestra g v t) where
  pad (i : I) : Pad (x.X i) (y.X i)
  e : I → ℝ
  duplex (i : I) : (pad i).Duplex (e i)
  small : g.bar e = 0

namespace Song

variable {x : Orchestra g v s} {y : Orchestra g v t} (d : Song x y)

abbrev reg : house v := Ac.piObj (fun i => (d.pad i).reg)

def U : Masks x.L y.L d.reg :=
  fun j k => packSb (fun i => (d.pad i).masks j k)

abbrev left (p : Symphony x) :=
  ∀ i, (d.pad i).Tracks (p.run i) (d.e i)

abbrev right (q : Symphony y) :=
  ∀ i, (d.pad i).swap.Tracks (q.run i) (d.e i)


lemma coords (j k) : Coords (d.U j k) (fun i => (d.pad i).masks j k) :=
  pack_coords _

lemma swaps (k j) : Coords (d.U.swap k j) (fun i => (d.pad i).swap.masks k j) :=
  (d.coords j k).pull (cross _ _ _).hom

variable [BUP.Law] {p : Symphony x} {q : Symphony y}

lemma cert (h : d.left p) (k) : p.cert (d.U s.box k) :=
  p.certify (d.coords _ _) (fun i => h i k) d.small

lemma other (h : d.right q) (j) : q.cert (d.U.swap t.box j) :=
  q.certify (d.swaps _ _) (fun i => h i j) d.small

lemma pos (k) : x.seed.Positive (fun j => d.U j k) :=
  positive (u := fun i => (d.pad i).col k) (fun j => d.coords j k)
    (fun i => (d.duplex i).left k) d.small

lemma rev (j) : y.seed.Positive (fun k => d.U.swap k j) :=
  positive (u := fun i => (d.pad i).swap.col j) (fun k => d.swaps k j)
    (fun i => (d.duplex i).right j) d.small

lemma suited (h : d.left p) (k : d.right q) :
    d.U.Suited x.seed y.seed p.cert q.cert :=
  ⟨d.pos,d.rev,d.cert h,d.other k⟩

omit [BUP.Law] in
lemma read (p : Symphony x) (q : Symphony y) :
    p.prog.read q.prog (tempo g v).ℓ (d.U s.box t.box) =
      g.bar (fun i => (d.pad i).read (p.run i) (q.run i)) :=
  g.quot (((d.coords s.box t.box).second (fun i => (q.run i).p)).after (fun i => (p.run i).p))


omit [BUP.Law] in
private lemma ncopy {S : I → Ac.{0}} [∀ i, Abel (S i)] [∀ i, Measured (S i)]
    {A B : Ac.pi S} {U : Sb A} {V : Sb B} {u w e}
    (hu : Coords U u) (hv : Coords V w) (f : Mor A B)
    (h : ∀ i, Near (f.coord i) (u i) (w i) (e i)) (b : g.bar e = 0) :
    NCopy (g.lengths S) f U V where
  pull := by
    erw [← g.blur_detector.sub_inj, g.blur_sub hu, g.blur_sub (hv.pull f), eq_comm]
    apply (g.sub_eq _ _).mpr
    exact g.squeeze (fun _ => (len _).sbDist_nonneg _ _) (fun i => (h i).pull) b
  range := by
    have z := (g.quot ((Coords.range f).sup hv)).trans
      (g.squeeze (fun _ => (len _).nonneg _) (fun i => (h i).epi) b)
    rw [Length.SameSb,top_sup_eq,top_inf_eq,Length.sb_top,
      ← (g.lengths S).sb_add_quot (f.range ⊔ V),z,add_zero]


lemma copies (d' : Song x y) (l : d.left p) (r : d.right q)
    (l' : d'.left p) (r' : d'.right q)
    (c : ∀ i, (d.pad i).Copies (d'.pad i) (d.e i + d'.e i)) :
    g.bar (fun i => |(d.pad i).read (p.run i) (q.run i) -
      (d'.pad i).read (p.run i) (q.run i)|) = 0 := by
  choose f h using c
  rw [bar_abs,abs_eq_zero,bar_sub,sub_eq_zero,← d.read,← d'.read]
  refine duplicate x.good y.good p.valid q.valid (d.suited l r) (d'.suited l' r')
    (Ac.piMor f) (fun j k => ?_)
  exact ncopy (d.coords j k) (d'.coords j k) _ (fun i => h i j k)
    (by rw [bar_add,d.small,d'.small,add_zero])

end Song
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio
