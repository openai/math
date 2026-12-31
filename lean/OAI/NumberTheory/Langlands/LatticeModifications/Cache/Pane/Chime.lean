module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Loud
import OAI.NumberTheory.Langlands.IntegerDb
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.SelfTest

/-! Quiet and countably audible rows via sparse scanners. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG Filter Limits

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

section

variable {L : Metal} {r z : Row M L.C.Obj}
    (a : Rich Ω L r)

include a


theorem peals : Fanfare.Peals r :=
  a.selfTest

variable (b : Rich Ω L z)
include b

theorem cash (f g : r ⟶ z) (e : f.src = g.src) : f = g :=
  Row.hom_ext _ _ e (a.countable.choose_spec.2 b.pure.2 _ _ fun _ _ => by rw [f.comm,g.comm,e])

theorem quietRich : r.Across L.C.NoNeg z := by
  have h {X} (p : L.price.Icc 0 0 X) : L.price.Ioc (-1) (-1+1) X :=
    ⟨p.1 (by norm_num), by simpa using p.2⟩
  exact a.pure.mono (fun _ x => b.pure.mono fun _ y =>
    L.price.noNeg_heart ⟨_,h x⟩ ⟨_,h y⟩)

end

variable {Z : DGCat.{0}} {S : Scanner Z} {r z : Row M Z.Obj}
    (k : S.Good) (a : S.Fat Ω r)
include k a


theorem pealsFat (sparse : ∃ s ∈ S.high, Set.Countable s) : Fanfare.Peals r := by
  obtain ⟨s,m,c⟩ := sparse
  let T := s ∩ {j | Fanfare.Peals (r.map (S.read j))}
  have cT : T.Countable := c.mono Set.inter_subset_left
  have mt : T ∈ S.high := inter_mem m (a.mono fun _ => peals)
  choose b d t using fun j : T => j.2.2
  have := cT.to_subtype
  refine ⟨_,Set.countable_iUnion d,fun f g e => k.faithful a.warm.2 a.warm.2 f g ?_⟩
  apply (eventually_mem_set.mpr mt).mono
  intro j m
  apply t ⟨j,m⟩
  intro i h
  change (S.read j).map _ ≫ _ = (S.read j).map _ ≫ _
  rw [← Functor.map_comp,← Functor.map_comp,e i (Set.mem_iUnion.mpr ⟨⟨j,m⟩,h⟩)]


variable (b : S.Fat Ω z)
include b

theorem quietFat : r.Across Z.NoNeg z :=
  a.warm.mono (fun _ x => b.warm.mono fun _ y => k.noNeg x y)

theorem passFat (f : r.src ⟶ z.src)
    (v : ∀ᶠ t in S.high, (r.map (S.read t)).Pass (z.map (S.read t)) ((S.read t).map f)) :
    r.Pass z f := (k.extend f a b.warm.2 v).exists

theorem faith (f g : r ⟶ z)
    (v : ∀ᶠ t in S.high, Row.mapHom f (S.read t) = Row.mapHom g (S.read t)) :
    f = g :=
  k.row_ext a b.warm.2 _ _ (k.faithful a.warm.1 b.warm.1 _ _
    (v.mono fun _ h => congrArg Row.Hom.src h))

omit a b in
theorem darkScan [Stable Z] (X : Z.Obj) (v : ∀ᶠ t in S.high, IsZero ((S.read t).obj X)) :
    IsZero X := by
  have := k.iso (0 : X ⟶ X) (v.mono fun _ z =>
    ⟨𝟙 _,z.eq_of_src _ _,z.eq_of_src _ _⟩)
  exact (IsZero.iff_id_eq_zero _).mpr (IsIso.hom_inv_id (0 : X ⟶ X) |>.symm.trans (zero_comp))

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
