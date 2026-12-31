module

public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.CategoryTheory.Langlands.SeqRep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open CategoryTheory.Langlands

variable {J : Type} {U : UFrame J} {C : J → Ac.{0}} [∀ i, Abel (C i)]
  [Serre.Available.{0}] (P : ULPlan U C)

def seqRep : SeqRep P.cat C where
  rep X i := X.rep i
  image := P.map
  image_id := P.map_aid
  image_seq X Y Z f g := (P.map_seq X Y Z f g).symm
  image_sub X Y f g := (P.map_sub X Y f g).symm
  natural F G a h _ _ g := P.natural F G a h g

open scoped Ac

theorem sub_range_arrow {X Y : P.cat} {A : Mor X Y}
    {x : ∀ i, C i} {a : ∀ i, Mor (x i) (Y.rep i)}
    (h : P.seqRep.Arrow A a) :
    P.sub Y (fun i => (a i).range) = A.range := by
  cases h
  exact P.sub_range X Y _

variable {D : J → Ac.{0}} [∀ i, Abel (D i)] (Q : ULPlan U D)

/-- Transfer subimages under an exact functor and change of base. -/
theorem sub_thread {F f} (h : P.seqRep.Thread Q.seqRep F f) (hf : F.Exact)
    (X : P.cat) (Y : Q.cat)
    {A : Mor (F X) Y} {a : ∀ i, Mor (f i (X.rep i)) (Y.rep i)}
    (ha : Q.seqRep.Arrow A a)
    (s : ∀ i, Sb (X.rep i)) :
    Q.sub Y (fun i => (a i).push ((f i).sub (s i))) =
      A.push (F.sub (P.sub X s)) := by
  let Z := P.obj (fun i => (s i).obj)
    (P.ok_monic (fun i => (s i).incl) (fun i => (s i).incl_monic) (P.ok_rep X))
  have b := P.seqRep.image_arrow Z X (fun i => (s i).incl)
  have eq := (P.sub_congr X fun i => (Sb.range_incl (s i)).symm).trans (P.sub_range_arrow b)
  rw [eq, hf.sub_range, ← Mor.range_seq, ← Q.sub_range_arrow ((h.map b).seq ha)]
  exact Q.sub_congr Y fun _ => (Mor.range_seq _ _).symm

end OAI.NumberTheory.Langlands.ULPlan
