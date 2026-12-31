module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Opal

/-!
Pencil descends to Trim.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


section
variable {k : Type} [Field k] {A B P : Space k}

private lemma wallSquare (r : A ⟶ B) :
    IsPullback prod.fst
      (prod.lift (prod.fst ≫ r) (prod.snd (X:=A) (Y:=P))) r prod.fst := by
  refine .of_bot ?_ (prod.lift_fst ..).symm (prod.isPullback ..)
  rw [prod.lift_snd]
  exact prod.isPullback ..

end
namespace Shape
variable {R : Roster} {S : Shape R} {l m n : ℕ} [NeZero l] [NeZero n]
variable (h : S.Fits m n) (g : (l : ℕ∞) ≤ m)
variable {X Y U V : Space R.k} {f : X ⟶ S.atlas l}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

variable [ChartDimAPI R.k] [S.River] [S.Tidy] [S.Hall]

lemma onyx {P : Space R.k} (hp : PerfectQP P) (pp : PQPProper (toPt P))
    {H : GD X} (hx : Cup.Stage (S.gd l) H f)
    (j : X ⟶ P) (hj : H.src ≫ j = H.tgt ≫ j) (cc : ClosedImm (prod.lift f j))
    {a : U ⟶ S.atlas n} {u : U ⟶ X}
    (s : IsPullback a u (S.forget (g.trans h.le)) f) :
    ∃ (Z : Space R.k) (p : Z ⟶ S.trim m) (k : Z ⟶ P) (b : U ⟶ Z),
      Charted Z ∧ PQPProper p ∧ IsPullback a b (S.bridge h) p ∧
      b ≫ k = u ≫ j := by
  let i := prod.lift a (u ≫ j)
  have c : ClosedImm i := by
    refine ChartedAPI.closed_base (u:=u) cc (IsPullback.flip (.of_right ?_ ?_ (wallSquare (S.forget (g.trans h.le)) (P:=P))))
    · rwa [show i ≫ prod.fst = a from prod.lift_fst .., prod.lift_fst]
    · apply prod.hom_ext <;> simp [i]
      rw [← Category.assoc,prod.lift_fst,s.w]

  have sq := wallSquare (S.bridge h) (P:=P)
  have ct := ((hall_PQP (S:=S) m).prod hp).charted
  refine Exists.elim ( ((River.bridge h).base sq).descends ct
    ((River.forget _).stays s hx.charted) c (saturated_of_ride ?sat)) ?_
  swap
  · rintro Z ⟨p,b,cz,cp,jt⟩
    refine ⟨Z, p ≫ prod.fst, p ≫ prod.snd, b, cz,
      (PQPProper.of_closedImm cz ct cp).comp (pp.base (prod.isPullback ..).flip), ?_, ?_⟩
    · simpa [i] using jt.paste_horiz sq
    rw [← Category.assoc,← jt.w]
    simp [i]
  intro W k v e
  have fst := congrArg (· ≫ prod.fst) e
  have snd := congrArg (· ≫ prod.snd) e
  simp [i] at fst snd
  rw [← Category.assoc (prod.lift ..), prod.lift_fst] at fst
  obtain ⟨t,ts,tt⟩ := opal_arrow h g (k ≫ a) (v ≫ prod.fst) (by simpa using fst)
  obtain ⟨F,hF⟩ := hx.cart
  have eq : t ≫ (S.gd l).src = (k ≫ u) ≫ f := by rw [ts,Category.assoc,s.w,Category.assoc]
  let t' := hF.pb.lift _ _ eq
  have eq' : (v ≫ prod.fst) ≫ S.forget (g.trans h.le) = (t' ≫ H.tgt) ≫ f := by
    have ff : F.arr ≫ (S.gd l).tgt = H.tgt ≫ f := Space.hom_ext (fun _ x => F.tgt x)
    rw [← tt, Category.assoc, ← ff, ← Category.assoc, hF.pb.lift_fst]
  let w := s.lift _ _ eq'
  have iv : w ≫ i = v := by
    apply prod.hom_ext
    · rw [Category.assoc, show i ≫ prod.fst = a from prod.lift_fst .., s.lift_fst]
    · rw [Category.assoc, show i ≫ prod.snd = _ from prod.lift_snd .., ← Category.assoc,
        s.lift_snd, Category.assoc, ← hj, ← Category.assoc, hF.pb.lift_snd]
      simpa using snd
  rintro _ ⟨z,rfl⟩
  rw [← iv]
  exact ⟨_,(ptMap_comp ..).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
