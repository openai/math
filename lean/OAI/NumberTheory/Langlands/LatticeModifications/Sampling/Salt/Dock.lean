module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Spring.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open Langlands

open Langlands.AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open Brooke

variable {P : Layer S}
  {C : Coast D O σ d} {C' : Coast D P σ d}
omit [NeZero O.level]

def Coast.str (C : Coast D O σ d) : C.Y.space ⟶ Strand S O.level :=
  C.Y.map ≫ O.forget

lemma Coast.zone (C : Coast D O σ d) :
    IsPullback C.Y.spIncl C.Y.special.base C.str (origin S O.level) :=
  C.Y.cart.paste_vert (base_pb O)

lemma Coast.cover (C : Coast D O σ d) :
    C.Y.generic = (Set.range (ptMap C.Y.spIncl))ᶜ := by
  rw [C.Y.cart.range_ptMap,(fibre_pb O).flip.range_ptMap]
  rfl

variable (u : Floe C' C)

def Floe.ice : Strand S P.level ⟶ Strand S O.level :=
  prod.lift (prod.fst .. ≫ R.ram u.p.e) (prod.snd .. ≫ S.forget u.p.le)

lemma Floe.edge :
    IsPullback (origin S P.level) (S.forget u.p.le) u.ice (origin S O.level) := by
  apply isPullback_of_app
  · exact hom_ext fun _ _ => Prod.ext ((R.ram_zero_iff _ _).mpr rfl) rfl
  · exact fun _ _ _ h _ => congrArg Prod.snd h
  · intro _ x y h
    exact ⟨x.2, Prod.ext (((R.ram_zero_iff _ _).mp (congrArg Prod.fst h)).symm) rfl,
      congrArg Prod.snd h⟩

lemma Floe.heat :
    P.forget ≫ u.ice = u.p.map ≫ O.forget :=
  hom_ext fun _ x => Prod.ext (u.p.t x).symm (u.p.base x).symm

lemma Floe.over :
    C'.str ≫ u.ice = u.g ≫ C.str := by
  rw [Coast.str, Category.assoc,u.heat,← Category.assoc,u.total.w]; rfl

structure Dock where
  W : Space R.k
  Z : Space R.k
  a : W ⟶ Strand S P.level
  p : W ⟶ C.Y.space
  b : Z ⟶ S.atlas P.level
  q : Z ⟶ C.Y.special.space
  v : Z ⟶ W
  top : IsPullback a p u.ice C.str
  left : IsPullback b q (S.forget u.p.le) C.Y.special.base
  mid : IsPullback b v (origin S P.level) a
  right : IsPullback v q p C.Y.spIncl
  i : C'.Y.space ⟶ W
  ia : i ≫ a = C'.str
  ip : i ≫ p = u.g
  j : C'.Y.special.space ⟶ Z
  jb : j ≫ b = C'.Y.special.base
  jq : j ≫ q = u.k
  high : IsPullback j C'.Y.spIncl v i

private lemma spans {X Y A B : Space R.k} {a : A ⟶ X} {b : A ⟶ Y}
    {Z : Space R.k} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g)
    (r : B ⟶ X) (s : B ⟶ Y) (e : r ≫ f = s ≫ g) :
    ∃ j, j ≫ a = r ∧ j ≫ b = s :=
  ⟨h.lift _ _ e, h.lift_fst .., h.lift_snd ..⟩

lemma Floe.dock [Mono C.Y.spIncl] : Nonempty (Dock u) := by
  have basic {X Y Z : Space R.k} (r : X ⟶ Z) (s : Y ⟶ Z) :
      ∃ (W : Space R.k) (a : W ⟶ X) (p : W ⟶ Y), IsPullback a p r s := ⟨_,_,_,pb.isPullback r s⟩
  obtain ⟨W,a,p,top⟩ := basic u.ice C.str
  obtain ⟨Z,v,q,right⟩ := basic p C.Y.spIncl
  obtain ⟨b,ba,bq⟩ := spans u.edge (v ≫ a) (q ≫ C.Y.special.base) (by
    rw [Category.assoc,top.w,← Category.assoc,right.w,Category.assoc,C.zone.w,Category.assoc])
  have mid := IsPullback.of_right (by
    rw [bq,top.w]
    exact (right.paste_vert C.zone).flip) ba u.edge.flip
  have left := IsPullback.of_right (by
    rw [ba,← C.zone.w]
    exact right.paste_horiz top) bq u.edge
  obtain ⟨i,ia,ip⟩ := spans top _ _ u.over
  obtain ⟨j,jb,jv⟩ := spans mid C'.Y.special.base (C'.Y.spIncl ≫ i)
    (by rw [← C'.zone.w, Category.assoc,ia])
  have high := IsPullback.of_right (by rw [jb,ia]; exact C'.zone.flip) jv mid
  exact ⟨W,Z,a,p,b,q,v,top,left,mid,right,i,ia,ip,j,jb,
    (cancel_mono C.Y.spIncl).mp (by
      rw [Category.assoc,← right.w,← Category.assoc,jv,Category.assoc,ip,u.comm]), high⟩

variable {u}

lemma Dock.open_ (w : Dock u) :
    C'.Y.generic = ptMap (w.i ≫ w.p) ⁻¹' C.Y.generic := by
  rw [C.cover,C'.cover,w.high.flip.range_ptMap,w.right.range_ptMap]
  ext x; simp [ptMap_comp]
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
