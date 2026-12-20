module
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Matrix
public import OAI.NumberTheory.RankCircuits.HPerm
public import OAI.NumberTheory.RankCircuits.Grid.Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA

@[internal] def HP (S A : Obj.{0}) : Obj := ★(Port S A)

variable {S A B : Obj.{0}}

@[internal] def hpGet (x : HP S A) : S ⟶ᵢ A := ★(x.get)

instance : CoeFun (HP S A) (fun _ => S → A) :=
  ⟨fun x s => hpGet x s⟩

@[internal] def hpPut (x : HP S A) (s : S) (a : A) : S := ★(x.put s a)

@[internal] def hpFree (x : HP S A) {T : Obj} (f : S ⟶ᵢ T) : Prop := ★(x.Free f)

@[internal] def hpOrth (x : HP S A) (y : HP S B) : Prop := ★(x.Orth y)

@[internal] def hpSub (x : HP S A) (y : HP A B) : HP S B := ★(x.sub y)


@[internal] def hpPair (x : HP S A) (y : HP S B) (h : hpOrth x y) :
    HP S (A ×ᵢ B) := ★(x.pair y h)

@[internal] def hpFull (e : HEquiv S A) : HP S A := ★(Port.full e)

@[internal] def hpFst : HP (A ×ᵢ B) A := ★(Port.fst)

@[internal] def hpSnd : HP (A ×ᵢ B) B := ★(Port.snd)

abbrev zMat (S : Obj.{0}) : Obj := HMatrix S S ℤ

@[internal] def hpVary (x : HP S A) (M : S ⟶ᵢ zMat A) : zMat S :=
  ★(x.vary M)

@[internal] def hpInf (x : HP S A) (M : zMat A) : zMat S :=
  ★(x.infM M)

lemma hpOrth.symm {x : HP S A} {y : HP S B} : hpOrth x y → hpOrth y x := by
  standardize
  exact Port.Orth.symm

lemma hpSub_apply (x : HP S A) (y : HP A B) (s : S) :
    hpSub x y s = y (x s) := by standardize; rfl

lemma hpPair_apply (x : HP S A) (y : HP S B) (h : hpOrth x y) (s : S) :
    hpPair x y h s = ipair (x s) (y s) := by standardize; rfl

example [HIdx S] [ha : HFinite A] [hb : HFinite B] (x : HP S A) (y : HP S B) (h : hpOrth x y)
    (P : zMat A) (M : S ⟶ᵢ zMat B) (hM : hpFree x M) :
    hpInf x P * hpVary y M = hpVary y M * hpInf x P := by
  standardize with h hM ha hb
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  exact h.vary_comm (Port.free_const P) hM

end OAI.NumberTheory.RankCircuits.Pas
