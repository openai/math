module

public import OAI.NumberTheory.Langlands.LatticeModifications.Corr.Splice
public import OAI.NumberTheory.Langlands.AG.Cancel

/-! # Splicing formula

The issue is precanonical choices of pullbacks; in collapsing two
binds we accept a user-supplied square on which to compute.
-/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
    {P V W A B Q : Space k}
    {h : B ⟶ A} (β : Op h)
    {g : W ⟶ V} {d : V ⟶ A}
    {j : pb h d ⟶ W} {b : Q ⟶ B} {p : Q ⟶ P}


lemma route_base {m : P ⟶ V} {T : Space k} {u : T ⟶ W} {v : T ⟶ P}
    (pj : BProper j) (rg : BRep g)
    (ej : j ≫ g = pb.snd _ _)
    (s : IsPullback u v g m)
    (q : IsPullback b p h (m ≫ d)) :
    ∃ (c : Q ⟶ T) (ec : c ≫ v = p) (_ : BProper c),
      c ≫ u = pb.lift b (p ≫ m) q.w ≫ j ∧
      (route d j ej β).base s = (β.base q).post c ec := by
  let z := pb.lift b (p ≫ m) q.w
  have r : IsPullback z p (pb.snd h d) m :=
    .of_right q rfl (pb.isPullback ..)
  obtain ⟨c,w,e⟩ := s.exists_lift (z ≫ j) p (by rw [Category.assoc,ej]; rfl)
  have sq : IsPullback z c j u := .of_bot (by rw [e,ej]; exact r) w.symm s
  refine ⟨c,e,pj.base sq,w,?_⟩
  change (((β.base (pb.isPullback h d)).post j ej).base s) = _
  rw [post_base _ pj rg s sq e r,base_base]
  rfl


variable {X Y Z : Space k}

lemma collapse {l : Y ⟶ X} {f : P ⟶ X} (α : Op f) {i : P ⟶ Y}
    {a : Y ⟶ V} {o : pb g a ⟶ Z} {z : Z ⟶ X} {cl : Q ⟶ Z}
    (pi : BProper i) (rl : BRep l) (pj : BProper j) (rg : BRep g) (po : BProper o) (rz : BRep z)
    (ei : i ≫ l = f) (ej : j ≫ g = pb.snd _ _) (eo : o ≫ z = pb.snd _ _ ≫ l)
    (q : IsPullback b p h (i ≫ a ≫ d))
    (ecl : cl ≫ z = p ≫ f)
    (hc : ∀ w : Q ⟶ pb g a,
      w ≫ pb.snd .. = p ≫ i →
      w ≫ pb.fst .. = pb.lift b (p ≫ i ≫ a) q.w ≫ j →
      w ≫ o = cl) :
    bind a o eo (α.post i ei) (route d j ej β) =
      (α.thenOp (β.base q)).post cl ecl := by
  subst f
  have t := pb.isPullback g a
  obtain ⟨_,n,v,r⟩ := obtain_pb (pb.snd g a) i
  obtain ⟨c,e,pc,w,hc'⟩ := route_base β pj rg ej (r.paste_horiz t) q
  have eb : (c ≫ n) ≫ o = cl :=
    hc _ (by rw [Category.assoc,r.w,← Category.assoc,e]) w

  subst cl
  have en : n ≫ pb.snd _ _ ≫ l = v ≫ i ≫ l := by
    rw [← Category.assoc,r.w,Category.assoc]
  have ec : c ≫ v ≫ i ≫ l = p ≫ i ≫ l := by rw [← Category.assoc,e]
  have rv := (rg.base t).base r
  have pn := pi.base r.flip
  rw [bind_apply,thenOp,
    post_thenAs _ _ pi rl (rg.base t) r rfl rfl rfl en,
    base_base,hc',
    thenAs_post _ _ (pi.rep.comp rl) pc rv e rfl rfl ec,
    post_post _ pc pn ((rg.base t).comp rl) ec en
      (show (c ≫ n) ≫ _ = _ by rw [Category.assoc,en,ec]),
    post_post _ (pc.comp pn) po rz _ _ ecl]

lemma base_shadow {a a' : P ⟶ A} (e : a = a') (q : IsPullback b p h a)
    (q' : IsPullback b p h a') : β.base q = β.base q' := by subst a'; rfl

lemma shade {u : B ⟶ Y} {a : A ⟶ X} {v : Y ⟶ X} (α : Op a)
    (e : u ≫ v = h ≫ a) :
    (α.thenOp β).post u e = (α.thenAs β e.symm).post (f := v) u rfl := by
  suffices ∀ (m : B ⟶ X) (s : h ≫ a = m) (t : u ≫ v = m),
      (α.thenOp β).post u e = (α.thenAs β s).post u t from this _ _ _
  rintro _ rfl
  intro
  rfl


end OAI.NumberTheory.Langlands.AG.Op
namespace OAI.NumberTheory.Langlands.LatticeModifications.Corr

open AG Space chain

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {u v r s : List (Step n E)}
    [BM (Space k)] [Biv (Space k)]
    [ProperCancel (Space k)] [PairProper p k n E]


lemma outer_p : BProper (outer p k u v r) :=
  .of_comp
    (((pair.fst_proper ..).base (pb.isPullback ..)).comp (pair.fst_proper ..))
    (pair.fst_proper p k u r).rep

lemma outRight_p : BProper (outRight p k u v r) :=
  .of_comp ((pair.fst_proper ..).base (pb.isPullback ..))
    (pair.fst_proper p k (u++r) (v++r)).rep

lemma outLeft_p : BProper (outLeft p k u v r) :=
  .of_comp ((pair.fst_proper ..).base (pb.isPullback ..))
    (pair.fst_proper p k (r++u) (r++v)).rep

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

omit [ProperCancel (Space k)] in
lemma pair_p : BProper (pair.fst p k u v ≫ src ..) :=
  (pair.fst_proper ..).comp (src_proper ..)

lemma splice_p : BProper (splice p k u v r s) :=
  .of_comp ((pair_p.base (pb.isPullback ..)).comp pair_p)
    (pair_p (u := u++r) (v := v++s)).rep


lemma compose (α : Corr p k u v) (β : Corr p k v r) :
    rel (thenCorr α β) = Op.bind (pair.snd ..) (outer ..) rfl (rel α) β := by
  have rf := (src_proper p k u).rep
  have rg := (pair.fst_proper p k u v).rep
  have rh := (pair.fst_proper p k v r).rep.base (pb.isPullback _ (pair.snd p k u v))
  erw [thenCorr,Op.bind_apply,rel,Op.thenAsₗ_apply,
    Op.thenAs_post (g := pb.snd (pair.fst p k v r) (pair.snd p k u v) ≫ pair.fst ..) _ _
      rf outer_p (pair.fst_proper ..).rep rfl rfl rfl (by rfl),Op.thenOp,
    ← Op.assoc _ _ _ rf rg rh rfl (by rfl) rfl rfl]
  rfl

section
omit [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)] [PairProper p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

/-- After both left and right appetizers. -/
lemma bothSquare :
    IsPullback (pb.snd (pair.fst p k u v) (chain.left _ _ _ r) ≫ chain.right ..) (pb.fst ..)
      (src ..) (pair.fst .. ≫ tgt ..) :=
  (pb.isPullback ..).flip.paste_horiz (chain.isPullback ..).flip

lemma two_src :
    pb.snd (pair.fst p k u v) (chain.left _ _ _ r) ≫ src .. =
      pb.fst .. ≫ pair.fst .. ≫ src .. := by
  rw [← Category.assoc,pb.condition]
  rfl

lemma out_src :
    outRight p k u v r ≫ pair.fst .. ≫ src .. =
      pb.fst .. ≫ pair.fst .. ≫ src .. :=
  two_src

end

lemma switch (α : Corr p k u v) :
    rel (Corr.right r α) =
      ((rel α).thenOp ((orient p k r).base bothSquare)).post (outRight ..) out_src := by
  have rf := (src_proper p k u).rep
  have rt := (src_proper p k (u++r)).rep
  have rg := (pair.fst_proper p k u v).rep
  have t := (chain.isPullback p k u r).flip
  have rl := (src_proper p k r).rep.base t
  have q := pb.isPullback (pair.fst p k u v) (chain.left _ _ _ r)
  change ((orient ..).thenOp ((α.base q).post (outRight ..) _)) = _
  rw [Op.thenOp, Op.thenAs_post _ (α.base q) rt outRight_p (pair.fst_proper ..).rep
        (by rfl) rfl two_src out_src, orient_append,
    Op.assoc _ _ _ rf rl (rg.base q) left_src two_src q.w.symm (by rfl),
    Op.interchange _ _ rg rl q rfl q.w.symm,
    Op.base_base,← Op.assoc _ _ _ rf rg (rl.base q.flip) rfl rfl rfl _]
  rfl

section
omit [BM (Space k)] [Biv (Space k)] [ProperCancel (Space k)] [PairProper p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

lemma out_east :
    outRight p k u v r ≫ pair.snd .. ≫ chain.right .. =
      pb.snd .. ≫ chain.right .. := by
  erw [outRight,pair.lift_snd_assoc,append_right]

lemma out_west :
    outRight p k u v r ≫ pair.snd .. ≫ chain.left .. =
      pb.fst .. ≫ pair.snd .. := by
  erw [outRight,pair.lift_snd_assoc,append_left]


lemma hatch
    {Q : Space k}
    {a : Q ⟶ pair p k r s}
    {m : Q ⟶ pb (pair.fst p k u v) (chain.left _ _ _ r)}
    {b : Q ⟶ pb (pair.fst p k r s) (chain.right _ _ v r)}
    (ba : b ≫ pb.fst .. = a)
    (bm : b ≫ pb.snd .. = m ≫ outRight .. ≫ pair.snd ..)
    (east : a ≫ pair.fst .. = m ≫ pb.snd .. ≫ chain.right ..)
    (h : a ≫ pair.fst .. ≫ src .. = (m ≫ pb.fst ..) ≫ pair.fst .. ≫ tgt ..)
    (w : Q ⟶ pb (pair.fst p k (v++r) (v++s)) (pair.snd _ _ (u++r) _))
    (wa : w ≫ pb.snd .. = m ≫ outRight ..)
    (wb : w ≫ pb.fst .. = b ≫ outLeft ..) :
    w ≫ outer .. = pb.lift _ _ h ≫ splice .. := by
  apply pair.hom_ext

  · change (w ≫ pb.snd ..) ≫ pair.fst .. = pb.lift _ _ h ≫ splice .. ≫ pair.fst ..
    rw [wa,splice,pair.lift_fst]
    apply append_ext
    · conv_rhs => rw [Category.assoc,append_left]
      change m ≫ pb.snd .. ≫ chain.left .. = m ≫ pb.fst .. ≫ pair.fst ..
      rw [pb.condition]
    · conv_rhs => rw [Category.assoc,append_right]
      exact east.symm
  · change (w ≫ pb.fst ..) ≫ pair.snd .. = pb.lift _ _ h ≫ splice .. ≫ pair.snd ..
    erw [wb,splice,pair.lift_snd,Category.assoc,outLeft,pair.lift_snd]
    apply append_ext
    · conv_rhs => rw [Category.assoc,append_left]
      rw [Category.assoc, append_left,← Category.assoc,bm,
        Category.assoc,Category.assoc,out_west]
      rfl
    · conv_rhs => rw [Category.assoc,append_right]
      rw [Category.assoc,append_right,← Category.assoc,ba]
      rfl

end

lemma tensor_splice (α : Corr p k u v) (β : Corr p k r s) :
    rel (tensor α β) =
      Op.bind (pair.fst .. ≫ chain.tgt ..) (splice ..) rfl (rel α) (rel β) := by
  let h := pair.fst p k r s
  let d := pair.fst p k u v ≫ tgt ..
  let a := pb.fst (h ≫ src ..) d
  let j := pair.fst p k (u++r) (v++s) ≫ src ..
  have t := bothSquare (p := p) (k := k) (u := u) (v := v) (r := r)
  have s' := pb.isPullback (h ≫ src ..) d
  obtain ⟨m,q,e⟩ := split_pb s' t
  have q' : IsPullback a m h (outRight .. ≫ pair.snd .. ≫ chain.right ..) := by
    rw [out_east]
    exact q
  have es : splice p k u v r s ≫ j = m ≫ pb.fst .. ≫ pair.fst .. ≫ src .. := by
    rw [← Category.assoc m,e]
    rfl
  rw [tensor_apply,compose,switch,Corr.left,
    Op.collapse _ _ outRight_p pair_p.rep outLeft_p (pair.fst_proper ..).rep
      outer_p pair_p.rep out_src (by rfl) (by rfl) q' es]
  · have pr := (src_proper p k r).rep
    have ps := (pair.fst_proper p k r s).rep
    erw [Op.base_shadow _ out_east q' q,Op.shade,Op.thenOp,
      Op.assoc _ _ _ pair_p.rep (pr.base t) (ps.base q) rfl es.symm e (by rfl),
      ← Op.thenAs_base _ _ pr ps (e := rfl) t q e s',Op.bind_apply]
    rfl
  · intro w wa wb
    have he : a ≫ h ≫ src .. = (m ≫ pb.fst ..) ≫ d := by rw [e]; exact s'.w
    have one : pb.lift _ _ he = 𝟙 _ := pb.hom_ext rfl e
    rw [hatch (a := a) (by rfl) (by rfl) q.w he w wa wb,one,Category.id_comp]

public lemma spliceRule : SpliceRule p k n E where
  outer_proper _ _ _ := outer_p
  splice_proper _ _ _ _ := splice_p
  compose := compose
  concat := tensor_splice

end OAI.NumberTheory.Langlands.LatticeModifications.Corr
