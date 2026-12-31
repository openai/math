module

public import OAI.NumberTheory.Langlands.OC.PrimeAct.PrimeGlue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResTensor

/-!
Incarnation law at primes.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace PrimeAct

variable {T : PlaceTower} {p : Nat.Primes} {n m : ℕ} {s : Scale} {B : Base}

variable [∀ n (v : Key T p n), (v.place B).Central]
  [(B.prime p).Central] (r : Realization s B)
  {A C : Wire s} {M : Mat A.space C.space (QpBar p)}

variable [PathAPI] [AdeleBoxBound] [LocalAPI] [B.Regular]
  [B.R.Grouping] [B.R.SlopeTensor]

variable (T p)

private theorem structural (g : A.space.grade = C.space.grade)
    (u : Mor (r.obj A).inB (r.obj C).inB)
    {f : ∀ i, A.space.basis i → C.space.basis i}
    (k : ∀ v : Key T p 0,
      r.loc v.pl A C (.ofFn f) = (v.place B).atL.map u) :
    (glue T p r).map A C (.ofFn f) = (B.prime p).atL.map u :=
  Stage.eq (n := 0) fun v =>
    ⟨_, Parse.ofFn g f, ((v.sector B).resL_map u).trans (k v).symm⟩

theorem glue_inc : (glue T p r).inc.Law Mat.Small where
  congr := by
    intro A C M N h e
    obtain ⟨n,k⟩ := (Stage.often T r A C h).exists
    symm
    dsimp only [inc]
    apply Stage.eq (n := n)
    intro v
    obtain ⟨_,z,q⟩ := k v
    exact ⟨_, z.congr e, q⟩
  id A := by
    dsimp only [inc]
    apply Stage.eq (n := 0)
    intro v
    refine ⟨.id _, Parse.ofFn rfl _, ?_⟩
    exact ((v.sector B).resL_aid _).trans ((r.loc_law v.pl).id A).symm
  add := by
    intro A C M N h k
    obtain ⟨n,hn,kn⟩ := ((Stage.often T r A C h).and (Stage.often T r A C k)).exists
    dsimp only [inc]
    apply Stage.eq (n := n)
    intro v
    obtain ⟨_,x,e⟩ := hn v
    obtain ⟨_,y,u⟩ := kn v
    refine ⟨_, x.add y, ?_⟩
    refine ((v.sector B).resL_add ((glue T p r).map A C M) ((glue T p r).map A C N)).trans ?_
    rw [e, u]
    exact ((r.loc_law v.pl).add (A := A) (B := C) x.tame y.tame).symm
  seq := by
    intro A C D M N h k
    obtain ⟨n,hn,kn⟩ := ((Stage.often T r A C h).and (Stage.often T r C D k)).exists
    dsimp only [inc]
    apply Stage.eq (n := n)
    intro v
    obtain ⟨_,x,e⟩ := hn v
    obtain ⟨_,y,u⟩ := kn v
    refine ⟨_, x.seq y, ?_⟩
    refine ((v.sector B).resL_seq ((glue T p r).map A C M) ((glue T p r).map C D N)).trans ?_
    rw [e, u]
    exact ((r.loc_law v.pl).seq (A := A) (D := D) (B := C) x.tame y.tame).symm
  tensor := by
    intro A C D E M N h k
    obtain ⟨n,hn,kn⟩ := ((Stage.often T r A C h).and (Stage.often T r D E k)).exists
    dsimp only [inc]
    apply Stage.eq (n := n)
    intro v
    obtain ⟨_,x,e⟩ := hn v
    obtain ⟨_,y,u⟩ := kn v
    refine ⟨_, x.tensor y, ?_⟩
    refine ((v.sector B).resL_tensor ((glue T p r).map A C M) ((glue T p r).map D E N)).trans ?_
    rw [e, u]
    exact ((r.loc_law v.pl).tensor (A := A) (B := C) (A' := D) (B' := E) x.tame y.tame).symm
  braid A C :=
    structural T p r (A := .pair A C) (C := .pair C A)
      (Nat.add_comm ..) (tBraid (r.obj A).inB (r.obj C).inB).hom
      fun v => (r.loc_law v.pl).braid A C
  assoc A C D :=
    structural T p r (A := .pair (.pair A C) D) (C := .pair A (.pair C D))
      (Nat.add_assoc ..) (tAssoc (r.obj A).inB (r.obj C).inB (r.obj D).inB).hom
      fun v => (r.loc_law v.pl).assoc A C D
  lUnit A :=
    structural T p r (A := .pair .one A) (C := A)
      (Nat.zero_add _) (tLUnit (r.obj A).inB).hom
      fun v => (r.loc_law v.pl).lUnit A
  rUnit A :=
    structural T p r (A := .pair A .one) (C := A)
      rfl (tRUnit (r.obj A).inB).hom
      fun v => (r.loc_law v.pl).rUnit A

end PrimeAct
end OAI.NumberTheory.Langlands.OC
