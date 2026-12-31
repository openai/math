module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch.WinchLevel

/-!
# Split on wire cuts
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
open ArithmeticIntersections Arith Transverse
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level) {X Y Z S : B.R.N}


abbrev payload (X S : B.R.N) := rail L X ⊗ₒ rail L S

private def lift {X Y S : B.R.N} (f : Mor (payload L X S) (payload L Y S)) :
    @Mor B.R.NG (X ⊗ₒ S) (Y ⊗ₒ S) :=
  L.liftArrow (L.H.strictClass.gen.map
    ((cable L X S).inv ≫ₐ f ≫ₐ (cable L Y S).hom))

section

variable (f : Mor (payload L X S) (payload L Y S))

private theorem strict : L.WireStrict (lift L f) :=
  ⟨_, ((cable L X S).inv ≫ₐ f ≫ₐ (cable L Y S).hom).property, rfl⟩

private theorem id (X S : B.R.N) :
    lift L (aid (payload L X S)) = aid _ := by
  erw [lift,Mor.aid_seq,IsoA.inv_hom,AF.map_aid]
  exact L.liftArrow_aid _

private theorem sum (g) : lift L (f+g) = lift L f + lift L g := by
  erw [lift, Mor.add_seq,Mor.seq_add,AF.map_add]
  exact L.liftArrow_add ..

set_option backward.isDefEq.respectTransparency.types false in
private theorem seq (g : Mor (payload L Y S) (payload L Z S)) :
    lift L (f ≫ₐ g) = lift L f ≫ₐ lift L g := by
  unfold lift
  erw [← L.liftArrow_seq, ← AF.map_seq]
  simp only [Mor.seq_assoc,IsoA.hom_inv_seq]

end


private theorem pullSplit (U : (L.wire X).Cut) (h : (L.wire X).Rational U)
    (s : Span ((take h) ▷ₐ rail L S) (payload L Y S) (payload L Z S)) :
    L.CanSplit (L.liftCut U) Y Z S := by
  obtain ⟨e,a,r,b,ll,rr,t⟩ := s
  let l : Mor (payload L Y S) (payload L X S) :=
    e.hom ≫ₐ ((take h) ▷ₐ rail L S)
  have ll' : lift L l ≫ₐ lift L a = aid _ :=
    (seq ..).symm.trans ((congrArg (lift L) ll).trans (id ..))
  have rr' : lift L r ≫ₐ lift L b = aid _ :=
    (seq ..).symm.trans ((congrArg (lift L) rr).trans (id ..))
  refine ⟨⟨_,_,ll'⟩,⟨_,_,rr'⟩,?_,⟨strict ..,strict ..⟩,⟨strict ..,strict ..⟩,?_⟩
  · change (lift L a ≫ₐ lift L l) + (lift L b ≫ₐ lift L r) = _
    erw [← seq,← seq,← sum]
    exact (congrArg (lift L) t).trans (id ..)
  · change (B.R.ng.map (lift L l)).range = _
    unfold lift l
    erw [← L.liftCut_range, Mor.seq_assoc e.hom,← Mor.seq_assoc, AF.map_seq]
    have k := (L.H.strictClass.gen.iso ((cable L Y S).symm.trans e)).hom_epic
    exact (congrArg (L.liftCut (X := X ⊗ₒ S)) (k.range_seq _)).trans
      (cylinder L U h S)


theorem compress [ResolutionAPI false] (H : Hoist (rail L) (len _))
    (c : Common (len B.R.N)) : L.Compress where
  fit A X := fit L H A
  split {ι} _ X Y Z p hp hr hr' := by
    choose U hU using fun t => (L.mem_range_liftCut_iff (p t)).mpr (hp t).2
    have h t : (L.wire (X t)).Rational (U t) := by
      rw [← cutRat L (U t),hU]
      exact (hp t).1
    have m t : L.H.rank (U t).obj = (B.R.ofNG (Y t)).rank := by
      rw [← cutSize L (U t),hU]
      exact hr t
    obtain ⟨S,k,v⟩ := spans H c fun t =>
      request L (Y t) (Z t) (U t) (h t) (m t) (hr' t)
    refine ⟨S,k, fun t => ?_⟩
    rw [← hU]
    exact pullSplit L (U t) (h t) (v t)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
