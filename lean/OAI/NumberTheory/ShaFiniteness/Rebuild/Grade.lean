module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Limits
public import OAI.NumberTheory.ShaFiniteness.Bin.Stable

/-!
# Grading on arrays of bin cuts
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS.Bin

variable {S : FS D} (b : S.Bin)

open Stage.Obj

theorem score_grade {X Y} (hx : b.Fine X) (hy : b.Fine Y)
    {T : D.R} (ht : T.Good D.n) (stable : b.H.On (S.tape.Stable T)) :
    let K := X ⊓ (S.tape.act T).comap Y
    let I := (S.tape.act T).map X ⊔ Y
    b.score [] X + b.score [] Y ≤
      b.score [] K + b.score [] I + T.cost D.n * (b.wt I - b.wt Y) := by
  simp only [score,wt,List.nil_append]
  linear_combination S.tape.deg_grade ht stable hx.cut.small hy.cut.small -
    b.a * (S.tape.act T).len_grade X Y

end FS.Bin

namespace Pack

variable (P : Pack D)

abbrev action (i : P.I) (T) := (P.S i.1).tape.act (Op.rename P.e T)

def ker (T : D.R) (X Y : P.Cuts) : P.Cuts := fun i =>
  X i ⊓ (P.action i T).comap (Y i)

def img (T : D.R) (X Y : P.Cuts) : P.Cuts := fun i =>
  (P.action i T).map (X i) ⊔ Y i

@[simp] theorem ker_one (X Y) : P.ker 1 X Y = X ⊓ Y := by
  funext i; simp [ker,action,Tape.act_one]

@[simp] theorem img_one (X Y) : P.img 1 X Y = X ⊔ Y := by
  funext i; simp [img,action,Tape.act_one]


theorem resp (i) : (P.b i).Respects P.e := P.respects _ _

variable {P} {X Y : P.Cuts} {T : D.R}

theorem Good.ker (hx : P.Good X) (hy : P.Good Y) (ht : T.Rat D.n) :
    P.Good (P.ker T X Y) := by
  intro i
  refine ⟨le_inf (hx i).lo ?_, inf_le_left.trans (hx i).hi,
    (hx i).cut.inf ((hy i).cut.comap (ht.rename (P.resp i).inj))⟩
  rw [← (P.action i T).gc]
  exact le_trans ((P.resp i).stable_rename_lo ht) (hy i).lo

theorem Good.img (hx : P.Good X) (hy : P.Good Y) (ht : T.Rat D.n) :
    P.Good (P.img T X Y) := by
  intro i
  exact ⟨(hy i).lo.trans le_sup_right,
    sup_le (((P.action i T).map_mono (hx i).hi).trans ((P.resp i).stable_rename_hi ht))
      (hy i).hi,
    ((hx i).cut.map (ht.rename (P.resp i).inj)).sup (hy i).cut⟩

namespace Bounded

theorem grade (hx : P.Bounded X) (hy : P.Bounded Y) (ht : T.Good D.n) :
    P.Bounded (P.ker T X Y) ∧ P.Bounded (P.img T X Y) := by
  let K := P.ker T X Y
  let I := P.img T X Y
  have gk : P.Good K := hx.good.ker hy.good ht.rat
  have gi : P.Good I := hx.good.img hy.good ht.rat

  have fk i : (P.b i).Fine (K i) := ⟨(gk i).lo,(gk i).hi,
    (hx.fine i).cut.inf ((hy.fine i).cut.comap (ht.rat.rename (P.resp i).inj))⟩
  have fi i : (P.b i).Fine (I i) := ⟨(gi i).lo,(gi i).hi,
    ((hx.fine i).cut.map (ht.rat.rename (P.resp i).inj)).sup (hy.fine i).cut⟩
  have bound := ((hx.reads0.add hy.reads0).sub
    ((gi.rank.sub hy.good.rank).const_mul (T.cost D.n))).bound
  have cmp i : (P.b i).score [] (X i) + (P.b i).score [] (Y i) -
      T.cost D.n * ((P.b i).wt (I i) - (P.b i).wt (Y i)) ≤
      (P.b i).score [] (K i) + (P.b i).score [] (I i) := by
    have g := (P.b i).score_grade (hx.fine i) (hy.fine i) (ht.rename (P.resp i).inj)
      ((P.resp i).stable_rename ht.rat)
    rw [Op.cost_rename (P.resp i).inj] at g
    exact sub_le_iff_le_add.mpr g
  exact ⟨bounded_of_lower fk bound (fun i =>
    (cmp i).trans (add_le_of_nonpos_right (fi i).score_nil_nonpos)),
    bounded_of_lower fi bound (fun i =>
    (cmp i).trans (add_le_of_nonpos_left (fk i).score_nil_nonpos))⟩

theorem inf (hx : P.Bounded X) (hy : P.Bounded Y) : P.Bounded (X ⊓ Y) := by
  simpa using (hx.grade hy Op.good_one).1

theorem sup (hx : P.Bounded X) (hy : P.Bounded Y) : P.Bounded (X ⊔ Y) := by
  simpa using (hx.grade hy Op.good_one).2

end Bounded
end Pack
end OAI.NumberTheory.ShaFiniteness
