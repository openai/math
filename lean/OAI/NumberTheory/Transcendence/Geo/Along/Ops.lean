module

public import OAI.NumberTheory.Transcendence.Geo.Along.Diag

/-!
# Operations on maps over maps of bases

* `f.shift`
* `Along.cone a b f g (h : f.Comm g a b)`
* `Along.single`, `singleCart`
* `Along.pair`, `pairCart`: square orientation as for `SFT.Cart.Comm`
* For compatibility of `Cell.cartAlong` with `map...Iso`, see
  `Along.comm_cartAlong_single`, `Along.comm_cartAlong_pair`, etc.
* For compatibility of actions with operations see
  `Along.IsCart.act_shift`, `Along.act_cartAlong`, etc. This includes
  definitions of corresponding actions on individual schemes
  (`SFT.Cart.act`) or diagrams (`SFT.CartNat.act`).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open FreeAbelianGroup (of)

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local simp] OAI.NumberTheory.Transcendence.Cell.functor_comp_obj OAI.NumberTheory.Transcendence.Cell.functor_id_obj
attribute [local simp] SFT.forget_obj' SFT.baseChangeFunctor_obj'

universe u

namespace OAI.NumberTheory.Transcendence.Cell.Along

variable {S T U V : Scheme.{u}}
  {A A' A'' : Cell (SFT S)} {B B' B'' : Cell (SFT T)} {C C' : Cell (SFT U)}
  {D : Cell (SFT V)}
  {u u' : S ⟶ T} {v v' : T ⟶ U} {w : S ⟶ U}

/-! ## Shift -/

def shift (f : Along A B u) (n : ℤ) : Along (A.shift n) (B.shift n) u :=
  ⟨shiftMap f.hom n ≫ (B.mapShiftIso _ n).inv⟩

lemma shift_hom (f : Along A B u) (n : ℤ) :
    (f.shift n).hom = shiftMap f.hom n ≫ (B.mapShiftIso _ n).inv := rfl

lemma IsCart.shift {f : Along A B u} (hf : f.IsCart) (n : ℤ) : (f.shift n).IsCart := by
  have := hf.isIso
  rw [IsCart, shift_hom]
  infer_instance

@[simp] lemma shift_hom_f (f : Along A B u) (n : ℤ) (i j) :
    (f.shift n).hom.f i j = f.hom.f i j := by
  rw [shift_hom, (B.mapShiftIso_inv_spot _ n j).pre]
  simp

@[simp] lemma shift_base_f (f : Along A B u) (n : ℤ) (i j) :
    (f.shift n).base.f i j = f.base.f i j := by
  simp [base_f]

lemma shift_base (f : Along A B u) (n : ℤ) :
    (f.shift n).base =
      (A.mapShiftIso (SFT.forget S) n).hom ≫ shiftMap f.base n ≫
        (B.mapShiftIso (SFT.forget T) n).inv := by
  ext i j
  rw [(A.mapShiftIso_hom_spot _ n i).post, (B.mapShiftIso_inv_spot _ n j).pre]
  simp

lemma shift_comp' (f : Along A B u) (g : Along B C v) (w : S ⟶ U)
    (e : u ≫ v = w) (n : ℤ) :
    (f.comp' g w e).shift n = (f.shift n).comp' (g.shift n) w e := by
  apply base_injective
  simp [shift_base]

lemma shift_vert (a : A ⟶ A') (n : ℤ) :
    (vert a).shift n = vert (shiftMap a n) := by
  apply base_injective
  ext
  simp

lemma shift_lcomp (f : Along A B u) (a : A' ⟶ A) (n : ℤ) :
    (f.lcomp a).shift n = (f.shift n).lcomp (shiftMap a n) := by
  rw [← vert_comp', shift_comp', shift_vert, vert_comp']

lemma shift_rcomp (f : Along A B u) (b : B ⟶ B') (n : ℤ) :
    (f.rcomp b).shift n = (f.shift n).rcomp (shiftMap b n) := by
  rw [← comp'_vert, shift_comp', shift_vert, comp'_vert]

lemma Comm.shift {f : Along A B u} {g : Along A' B' u} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : f.Comm g a b) (n : ℤ) :
    (f.shift n).Comm (g.shift n) (shiftMap a n) (shiftMap b n) := by
  rw [Comm, ← shift_lcomp, ← shift_rcomp, h.eq]

lemma shift_bc (B : Cell (SFT T)) (u : S ⟶ T) (n : ℤ) :
    (B.bc u).shift n =
      ((B.shift n).bc u).lcomp (B.mapShiftIso (SFT.baseChangeFunctor u) n).inv := by
  apply ext
  simp [shift_hom]

lemma comm_shiftZeroIso (f : Along A B u) :
    (f.shift 0).Comm f A.shiftZeroIso.hom B.shiftZeroIso.hom := by
  rw [comm_iff_base]
  ext i j
  simp [comp_f]
  exact (ZArrow.comp_delta B.bare.X (f.base.f i) j).symm

lemma comm_shiftAddIso (f : Along A B u) (m n : ℤ) :
    (f.shift (m + n)).Comm ((f.shift m).shift n)
      (A.shiftAddIso m n).hom (B.shiftAddIso m n).hom := by
  rw [comm_iff_base]
  ext i j
  simp [comp_f]
  exact (ZArrow.comp_delta B.bare.X (f.base.f i) j).symm

/-! ## Cone -/

open Sum (inl inr)
local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

section

variable (a : A ⟶ A') (b : B ⟶ B') (f : Along A B u) (g : Along A' B' u)

def cone (h : f.Comm g a b) : Along (Cell.cone a) (Cell.cone b) u :=
  ⟨coneMap a (bchMap u b) f.hom g.hom h.hom.symm ≫ (mapConeIso _ b).inv⟩

lemma cone_hom (h : f.Comm g a b) :
    (cone a b f g h).hom =
      coneMap a (bchMap u b) f.hom g.hom h.hom.symm ≫ (mapConeIso _ b).inv := rfl

variable (h : f.Comm g a b)

@[simp] lemma cone_hom_f_inl_inl (i j) :
    (cone a b f g h).hom.f (inl₀ i) (inl₀ j) = f.hom.f i j := by
  rw [cone_hom]
  exact ((mapConeIso_inv_spot_inl (SFT.baseChangeFunctor u) b j).pre
    (coneMap a (bchMap u b) f.hom g.hom h.hom.symm) (inl₀ i)).trans
    ((ZArrow.comp_id _).trans (coneMap_f_inl_inl ..))

@[simp] lemma cone_hom_f_inl_inr (i j) :
    (cone a b f g h).hom.f (inl₀ i) (inr₀ j) = 0 := by
  rw [cone_hom]
  exact ((mapConeIso_inv_spot_inr (SFT.baseChangeFunctor u) b j).pre
    (coneMap a (bchMap u b) f.hom g.hom h.hom.symm) (inl₀ i)).trans
    ((ZArrow.comp_id _).trans (coneMap_f_inl_inr ..))

@[simp] lemma cone_hom_f_inr_inl (i j) :
    (cone a b f g h).hom.f (inr₀ i) (inl₀ j) = 0 := by
  rw [cone_hom]
  exact ((mapConeIso_inv_spot_inl (SFT.baseChangeFunctor u) b j).pre
    (coneMap a (bchMap u b) f.hom g.hom h.hom.symm) (inr₀ i)).trans
    ((ZArrow.comp_id _).trans (coneMap_f_inr_inl ..))

@[simp] lemma cone_hom_f_inr_inr (i j) :
    (cone a b f g h).hom.f (inr₀ i) (inr₀ j) = g.hom.f i j := by
  rw [cone_hom]
  exact ((mapConeIso_inv_spot_inr (SFT.baseChangeFunctor u) b j).pre
    (coneMap a (bchMap u b) f.hom g.hom h.hom.symm) (inr₀ i)).trans
    ((ZArrow.comp_id _).trans (coneMap_f_inr_inr ..))

@[simp] lemma cone_base_f_inl_inl (i j) :
    (cone a b f g h).base.f (inl₀ i) (inl₀ j) = f.base.f i j := by
  simp [base_f]

@[simp] lemma cone_base_f_inl_inr (i j) :
    (cone a b f g h).base.f (inl₀ i) (inr₀ j) = 0 := by
  simp [base_f]

@[simp] lemma cone_base_f_inr_inl (i j) :
    (cone a b f g h).base.f (inr₀ i) (inl₀ j) = 0 := by
  simp [base_f]

@[simp] lemma cone_base_f_inr_inr (i j) :
    (cone a b f g h).base.f (inr₀ i) (inr₀ j) = g.base.f i j := by
  simp [base_f]

lemma cone_base :
    (cone a b f g h).base =
      (mapConeIso (SFT.forget S) a).hom ≫
        coneMap (bareMap a) (bareMap b) f.base g.base h.base.symm ≫
          (mapConeIso (SFT.forget T) b).inv := by
  let F := SFT.forget S
  let G := SFT.forget T
  let c := coneMap (bareMap a) (bareMap b) f.base g.base h.base.symm
  ext (i|i) (j|j)
  · symm
    exact ((mapConeIso_hom_spot_inl F a i).post (c ≫ (mapConeIso G b).inv) (inl₀ j)).trans
      ((ZArrow.id_comp _).trans
        (((mapConeIso_inv_spot_inl G b j).pre c (inl₀ i)).trans
          ((ZArrow.comp_id _).trans (by simp [c]))))
  · symm
    exact ((mapConeIso_hom_spot_inl F a i).post (c ≫ (mapConeIso G b).inv) (inr₀ j)).trans
      ((ZArrow.id_comp _).trans
        (((mapConeIso_inv_spot_inr G b j).pre c (inl₀ i)).trans
          ((ZArrow.comp_id _).trans (by simp [c]))))
  · symm
    exact ((mapConeIso_hom_spot_inr F a i).post (c ≫ (mapConeIso G b).inv) (inl₀ j)).trans
      ((ZArrow.id_comp _).trans
        (((mapConeIso_inv_spot_inl G b j).pre c (inr₀ i)).trans
          ((ZArrow.comp_id _).trans (by simp [c]))))
  · symm
    exact ((mapConeIso_hom_spot_inr F a i).post (c ≫ (mapConeIso G b).inv) (inr₀ j)).trans
      ((ZArrow.id_comp _).trans
        (((mapConeIso_inv_spot_inr G b j).pre c (inr₀ i)).trans
          ((ZArrow.comp_id _).trans (by simp [c]))))

lemma comm_inCone : g.Comm (cone a b f g h) (inCone a) (inCone b) := by
  apply comm_iff_hom.mpr
  apply (cancel_mono (mapConeIso (SFT.baseChangeFunctor u) b).hom).mp
  simp [cone_hom, map_inCone]

lemma comm_πCone : (cone a b f g h).Comm (f.shift 1) (πCone a) (πCone b) := by
  apply comm_iff_hom.mpr
  apply (cancel_mono (B.mapShiftIso (SFT.baseChangeFunctor u) 1).hom).mp
  simp [cone_hom, map_πCone, shift_hom]

end

lemma IsCart.cone {a : A ⟶ A'} {b : B ⟶ B'} {f : Along A B u} {g : Along A' B' u}
    (hf : f.IsCart) (hg : g.IsCart) (h : f.Comm g a b) : (cone a b f g h).IsCart := by
  have := hf.isIso
  have := hg.isIso
  rw [IsCart, cone_hom]
  infer_instance

lemma cone_comp' {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    {f : Along A B u} {g : Along A' B' u} {p : Along B C v} {q : Along B' C' v}
    (h : f.Comm g a b) (k : p.Comm q b c) (w : S ⟶ U) (e : u ≫ v = w) :
    (cone a b f g h).comp' (cone b c p q k) w e =
      cone a c (f.comp' p w e) (g.comp' q w e) (h.trans' k w e) := by
  apply base_injective
  rw [comp'_base]
  ext (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

section

variable {X X' : Cell (SFT S)}

lemma comm_vert_iff (a : A ⟶ A') (x : X ⟶ X') (s : A ⟶ X) (t : A' ⟶ X') :
    (vert s).Comm (vert t) a x ↔ s ≫ x = a ≫ t := by
  simp only [comm_iff_base, vert_base, ← mapMap_comp]
  exact bareMap_injective.eq_iff.trans eq_comm

lemma cone_vert (a : A ⟶ A') (x : X ⟶ X') (s : A ⟶ X) (t : A' ⟶ X')
    (h : s ≫ x = a ≫ t) :
    cone a x (vert s) (vert t) ((comm_vert_iff ..).mpr h) =
      vert (coneMap a x s t h) := by
  apply base_injective
  ext (i|i) (j|j) <;> simp

lemma cone_id (a : A ⟶ A') :
    cone a a (id A) (id A') (comm_refl a) = id _ := by
  rw [cone_vert (h := by simp), coneMap_id]

lemma cone_bc (b : B ⟶ B') (u : S ⟶ T) :
    cone (bchMap u b) b (B.bc u) (B'.bc u) (comm_bc u b) =
      ((Cell.cone b).bc u).lcomp (mapConeIso _ b).inv := by
  apply ext
  simp [cone_hom]

variable {Y Y' : Cell (SFT T)} {a : A ⟶ A'} {b : B ⟶ B'} {x : X ⟶ X'} {y : Y ⟶ Y'}
  {f : Along A B u} {g : Along A' B' u}

lemma Comm.lcomp {s : X ⟶ A} {t : X' ⟶ A'} (h : f.Comm g a b) (k : s ≫ a = x ≫ t) :
    (f.lcomp s).Comm (g.lcomp t) x b := by
  rw [← vert_comp', ← vert_comp']
  exact ((comm_vert_iff ..).mpr k).trans' h _ _

lemma Comm.rcomp {s : B ⟶ Y} {t : B' ⟶ Y'} (h : f.Comm g a b) (k : s ≫ y = b ≫ t) :
    (f.rcomp s).Comm (g.rcomp t) a y := by
  rw [← comp'_vert, ← comp'_vert]
  exact h.trans' ((comm_vert_iff ..).mpr k) _ _

lemma cone_lcomp {s : X ⟶ A} {t : X' ⟶ A'}
    (h : f.Comm g a b) (k : s ≫ a = x ≫ t) :
    (cone a b f g h).lcomp (coneMap x a s t k) =
      cone x b (f.lcomp s) (g.lcomp t) (h.lcomp k) := by
  rw [← vert_comp', ← cone_vert, cone_comp']
  simp only [vert_comp']

lemma cone_rcomp {s : B ⟶ Y} {t : B' ⟶ Y'}
    (h : f.Comm g a b) (k : s ≫ y = b ≫ t) :
    (cone a b f g h).rcomp (coneMap b y s t k) =
      cone a y (f.rcomp s) (g.rcomp t) (h.rcomp k) := by
  rw [← comp'_vert, ← cone_vert, cone_comp']
  simp only [comp'_vert]

lemma comm_coneMap {f' : Along X Y u} {g' : Along X' Y' u} {s : A ⟶ X} {t : A' ⟶ X'}
    {s' : B ⟶ Y} {t' : B' ⟶ Y'} (h : f.Comm g a b) (h' : f'.Comm g' x y)
    (k : s ≫ x = a ≫ t) (k' : s' ≫ y = b ≫ t')
    (hf : f.Comm f' s s') (hg : g.Comm g' t t') :
    (cone a b f g h).Comm (cone x y f' g' h') (coneMap a x s t k) (coneMap b y s' t' k') := by
  simp only [Comm, cone_lcomp, cone_rcomp, hf.eq, hg.eq]

end

lemma cone_cast {a : A ⟶ A'} {b : B ⟶ B'} {f : Along A B u} {g : Along A' B' u}
    (h : f.Comm g a b) (e : u = u') :
    (cone a b f g h).cast e = cone a b (f.cast e) (g.cast e) (h.cast e) := by cases e; rfl

/-! ## Single -/

variable {X X' : SFT S} {Y Y' : SFT T} {Z Z' : SFT U}

section

variable (u) (f : X.X ⟶ Y.X) (over : f ≫ Y.π = X.π ≫ u)

def single : Along (Cell.single X) (Cell.single Y) u :=
  ⟨singleMap (SFT.liftBC u f over) ≫ (mapSingleIso (SFT.baseChangeFunctor u) Y).inv⟩

lemma single_hom :
    (single u f over).hom =
      singleMap (SFT.liftBC u f over) ≫ (mapSingleIso (SFT.baseChangeFunctor u) Y).inv := rfl

@[simp] lemma single_hom_f (i j) :
    (single u f over).hom.f i j = of (SFT.liftBC u f over) := by
  simp [single_hom, comp_f]

@[simp] lemma single_base_f (i j) :
    (single u f over).base.f i j = of f := by simp [base_f]

lemma isCart_single (pb : IsPullback f X.π Y.π u) : (single u f over).IsCart := by
  rw [IsCart, single_hom]
  have := SFT.isIso_liftBC u f pb
  infer_instance

lemma single_comp' (v : T ⟶ U) (g : Y.X ⟶ Z.X) (h : g ≫ Z.π = Y.π ≫ v)
    (w : S ⟶ U) (e : u ≫ v = w) :
    (single u f over).comp' (single v g h) w e =
      single w (f ≫ g) (by rw [Category.assoc, h, ← Category.assoc, over,
        Category.assoc, e]) := by
  apply base_injective; ext; simp [comp_f]

lemma single_lcomp (a : X' ⟶ X) :
    (single u f over).lcomp (singleMap a) =
      single u (a.hom ≫ f) (by simp [over]) := by
  apply base_injective; ext; simp [comp_f]

lemma single_rcomp (b : Y ⟶ Y') :
    (single u f over).rcomp (singleMap b) =
      single u (f ≫ b.hom) (by simp [over]) := by
  apply base_injective; ext; simp [comp_f]

lemma comm_single (g : X'.X ⟶ Y'.X) (k : g ≫ Y'.π = X'.π ≫ u) (a : X ⟶ X') (b : Y ⟶ Y')
    (e : a.hom ≫ g = f ≫ b.hom) :
    (single u f over).Comm (single u g k) (singleMap a) (singleMap b) := by
  simp only [Comm, single_lcomp, single_rcomp, e]

end

lemma single_vert (a : X ⟶ X') :
    single (𝟙 S) a.hom (by simp) = vert (singleMap a) := by
  apply base_injective; ext; simp

abbrev singleCart (x : SFT.Cart u X Y) : Along (Cell.single X) (Cell.single Y) u :=
  single u x.hom x.over

lemma isCart_singleCart (x : SFT.Cart u X Y) : (singleCart x).IsCart :=
  isCart_single u _ _ x.pb

lemma comm_singleCart {x : SFT.Cart u X Y} {x' : SFT.Cart u X' Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : x.Comm x' a b) : (singleCart x).Comm (singleCart x') (singleMap a) (singleMap b) :=
  comm_single u _ _ _ _ a b h.eq

lemma singleCart_bc (Y : SFT T) (u : S ⟶ T) :
    singleCart (Y.cart u) =
      ((Cell.single Y).bc u).lcomp (mapSingleIso (SFT.baseChangeFunctor u) Y).inv := by
  apply base_injective
  ext i j
  rw [lcomp_base, (bc_base_spot (Cell.single Y) u j).pre]
  simp

/-! ## Pair -/

section

variable (u) (a : X ⟶ X') (b : Y ⟶ Y') (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X)
  (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
  (h : a.hom ≫ g = f ≫ b.hom)

abbrev pair : Along (Cell.pair a) (Cell.pair b) u :=
  cone _ _ (single u f hf) (single u g hg) (comm_single u _ _ _ _ a b h)

lemma isCart_pair (pf : IsPullback f X.π Y.π u) (pg : IsPullback g X'.π Y'.π u) :
    (pair u a b f g hf hg h).IsCart :=
  (isCart_single u _ _ pf).cone (isCart_single u _ _ pg) (comm_single u _ _ _ _ a b h)

end

abbrev pairCart (a : X ⟶ X') (b : Y ⟶ Y') (x : SFT.Cart u X Y)
    (x' : SFT.Cart u X' Y') (h : x.Comm x' a b) :
    Along (Cell.pair a) (Cell.pair b) u :=
  pair u a b x.hom x'.hom x.over x'.over h.eq

lemma isCart_pairCart {a : X ⟶ X'} {b : Y ⟶ Y'} {x : SFT.Cart u X Y}
    {x' : SFT.Cart u X' Y'} (h : x.Comm x' a b) :
    (pairCart a b x x' h).IsCart :=
  isCart_pair u _ _ _ _ _ _ h.eq x.pb x'.pb

lemma pairCart_bc (b : Y ⟶ Y') (u : S ⟶ T) :
    pairCart (b.baseChange u) b (Y.cart u) (Y'.cart u) (SFT.comm_baseChange b u) =
      ((Cell.pair b).bc u).lcomp (mapPairIso (SFT.baseChangeFunctor u) b).inv := by
  have hs (W : SFT T) :
      (singleCart (W.cart u)).hom = (mapSingleIso (SFT.baseChangeFunctor u) W).inv := by
    rw [singleCart_bc, lcomp_hom, bc_hom, Category.comp_id]
  apply ext
  simp only [pairCart, pair, cone_hom, hs, lcomp_hom, bc_hom, Category.comp_id,
    mapPairIso, Iso.trans_inv, coneIso_inv]
  rfl

lemma pairCart_comp' {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    {x : SFT.Cart u X Y} {x' : SFT.Cart u X' Y'} {y : SFT.Cart v Y Z} {y' : SFT.Cart v Y' Z'}
    (h : x.Comm x' a b) (k : y.Comm y' b c) (w : S ⟶ U) (e : u ≫ v = w) :
    (pairCart a b x x' h).comp' (pairCart b c y y' k) w e =
      pairCart a c ((x.comp y).cast e) ((x'.comp y').cast e) ((h.trans k).cast e) := by
  simp only [pairCart, pair, cone_comp', single_comp', SFT.Cart.cast_hom, SFT.Cart.comp_hom]

lemma pair_vert {W W' : SFT S} (a : X ⟶ X') (b : W ⟶ W') (s : X ⟶ W)
    (t : X' ⟶ W') (h : s ≫ b = a ≫ t) :
    pair (𝟙 _) a b s.hom t.hom (by simp) (by simp) (congrArg SFT.Hom.hom h.symm) =
      vert (pairMap a b s t h) := by
  unfold pairMap
  rw [← cone_vert]
  simp only [pair, single_vert]

/-! ## Compatibility with maps of diagrams -/

lemma shift_base_spot {f : Along A B u} {i j x} (h : f.base.Spot i j x) (n : ℤ) :
    (f.shift n).base.Spot i j x := by
  refine ⟨⟨?_, fun k hk => ?_⟩, fun k hk => ?_⟩ <;> rw [shift_base_f]
  · exact h.eq
  · exact h.off _ hk
  · exact h.off' _ hk

lemma single_base_spot (u : S ⟶ T) (f : X.X ⟶ Y.X) (over) :
    (single u f over).base.Spot () () (of f) :=
  ⟨⟨by simp, by rintro ⟨⟩; simp⟩, by rintro ⟨⟩; simp⟩

section

variable {a : A ⟶ A'} {b : B ⟶ B'} {f : Along A B u} {g : Along A' B' u}
  (h : f.Comm g a b)

lemma cone_base_spot_inl {i j x} (hf : f.base.Spot i j x) :
    (cone a b f g h).base.Spot (inl i) (inl j) x :=
  ⟨⟨by simp [hf.eq], by rintro (_ | _) <;> simp; exact hf.off _⟩,
    by rintro (_ | _) <;> simp; exact hf.off' _⟩

lemma cone_base_spot_inr {i j x} (hg : g.base.Spot i j x) :
    (cone a b f g h).base.Spot (inr i) (inr j) x :=
  ⟨⟨by simp [hg.eq], by rintro (_ | _) <;> simp; exact hg.off _⟩,
    by rintro (_ | _) <;> simp; exact hg.off' _⟩

end

lemma compare_comm_base {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} {i i' j j' x y m n}
    (hf : f.base.Spot i j x) (hg : g.base.Spot i' j' y)
    (ha : a.Spot i i' m) (hb : b.Spot j j' n)
    (e : ZArrow.comp (ZArrow.bareZ m) y = ZArrow.comp x (ZArrow.bareZ n))
    (k) :
    (bareMap a ≫ g.base).f i k = (f.base ≫ bareMap b).f i k :=
  ((ha.map _).comp hg).compare (hf.comp (hb.map _)) e k

section
universe v w
variable {J : Type w} [Category.{v} J] {F : J ⥤ SFT S} {G : J ⥤ SFT T}
  {M N : Cell J}

lemma comm_cartAlong_shift (M : Cell J) (c : SFT.CartNat u F G) (n : ℤ) :
    ((M.shift n).cartAlong c).Comm ((M.cartAlong c).shift n)
      (M.mapShiftIso F n).hom (M.mapShiftIso G n).hom := by
  rw [comm_iff_base]
  ext i
  exact compare_comm_base ((M.shift n).cartAlong_base_spot c i)
    (shift_base_spot (M.cartAlong_base_spot c i) n)
    (M.mapShiftIso_hom_spot F n i) (M.mapShiftIso_hom_spot G n i) (by simp) _

lemma comm_cartAlong_single (c : SFT.CartNat u F G) (z : J) :
    ((Cell.single z).cartAlong c).Comm (singleCart (c.app z))
      (mapSingleIso F z).hom (mapSingleIso G z).hom := by
  rw [comm_iff_base]
  ext ⟨⟩ ⟨⟩
  simp [comp_f, ((Cell.single z).cartAlong_base_spot c ()).eq]

lemma comm_cartAlong_cone (c : SFT.CartNat u F G) (a : M ⟶ N) :
    ((Cell.cone a).cartAlong c).Comm
      (cone (mapMap F a) (mapMap G a) _ _ (Cell.comm_cartAlong c a))
      (mapConeIso F a).hom (mapConeIso G a).hom := by
  rw [comm_iff_base]
  ext (i|i)
  · exact compare_comm_base ((Cell.cone a).cartAlong_base_spot c (inl i))
      (cone_base_spot_inl (Cell.comm_cartAlong c a) (M.cartAlong_base_spot c i))
      (mapConeIso_hom_spot_inl F a i) (mapConeIso_hom_spot_inl G a i) (by simp) _
  · exact compare_comm_base ((Cell.cone a).cartAlong_base_spot c (inr i))
      (cone_base_spot_inr (Cell.comm_cartAlong c a) (N.cartAlong_base_spot c i))
      (mapConeIso_hom_spot_inr F a i) (mapConeIso_hom_spot_inr G a i) (by simp) _

lemma comm_cartAlong_pair (c : SFT.CartNat u F G) {x y : J} (a : x ⟶ y) :
    ((Cell.pair a).cartAlong c).Comm
      (pairCart _ _ _ _ (c.comm a)) (mapPairIso F a).hom (mapPairIso G a).hom := by
  rw [mapPairIso_hom, mapPairIso_hom]
  exact (comm_cartAlong_cone c (singleMap a)).comp
    (comm_coneMap (Cell.comm_cartAlong c (singleMap a)) (comm_singleCart (c.comm a))
      _ _ (comm_cartAlong_single c x) (comm_cartAlong_single c y))

end

/-! ## Compatibility with postcomposition -/

attribute [local implicit_reducible] SFT.postFunctor
attribute [local simp] SFT.postFunctor_obj'

section
variable (u) [IsSFT u]

lemma shift_toPost (A : Cell (SFT S)) (n : ℤ) :
    (A.toPost u).shift n =
      ((A.shift n).toPost u).rcomp (A.mapShiftIso (SFT.postFunctor u) n).hom := by
  apply base_injective
  rw [rcomp_base]
  ext i
  exact (shift_base_spot (A.toPost_base_spot u i) n).compare
    (((A.shift n).toPost_base_spot u i).comp
      ((A.mapShiftIso_hom_spot (SFT.postFunctor u) n i).map _)) (by simp) _

lemma single_toPost (X : SFT S) :
    single u (Y := X.post u) (𝟙 X.X) (by simp) =
      ((Cell.single X).toPost u).rcomp (mapSingleIso (SFT.postFunctor u) X).hom := by
  apply base_injective
  ext ⟨⟩ ⟨⟩
  simp [comp_f, ((Cell.single X).toPost_base_spot u ()).eq]

lemma cone_toPost (a : A ⟶ A') :
    cone a (postMap u a) _ _ (comm_toPost u a) =
      ((Cell.cone a).toPost u).rcomp (mapConeIso (SFT.postFunctor u) a).hom := by
  apply base_injective
  rw [rcomp_base]
  ext (i|i)
  · exact (cone_base_spot_inl (comm_toPost u a) (A.toPost_base_spot u i)).compare
      (((Cell.cone a).toPost_base_spot u (inl i)).comp
        ((mapConeIso_hom_spot_inl (SFT.postFunctor u) a i).map _)) (by simp) _
  · exact (cone_base_spot_inr (comm_toPost u a) (A'.toPost_base_spot u i)).compare
      (((Cell.cone a).toPost_base_spot u (inr i)).comp
        ((mapConeIso_hom_spot_inr (SFT.postFunctor u) a i).map _)) (by simp) _

lemma pair_toPost (a : X ⟶ X') :
    pair u a (a.post u) (𝟙 X.X) (𝟙 X'.X) (by simp) (by simp) (by simp) =
      ((Cell.pair a).toPost u).rcomp (mapPairIso (SFT.postFunctor u) a).hom := by
  rw [mapPairIso_hom, ← rcomp_rcomp, ← cone_toPost, cone_rcomp]
  simp only [pair, single_toPost]
  rfl

end

/-! ## Compatibility with actions -/

lemma IsCart.act_shift {f : Along A B u} (hf : f.IsCart) (n : ℤ)
    (σ : S ⟶ S) (e : σ ≫ u = u) :
    (hf.shift n).act σ e = (hf.act σ e).shift n := by
  apply (hf.shift n).comp_injective _ e
  simp only [← shift_comp', act_fac]

lemma IsCart.act_cone {a : A ⟶ A'} {b : B ⟶ B'} {f : Along A B u} {g : Along A' B' u}
    (hf : f.IsCart) (hg : g.IsCart) (h : f.Comm g a b) (σ : S ⟶ S) (e : σ ≫ u = u) :
    (hf.cone hg h).act σ e =
      Along.cone a a (hf.act σ e) (hg.act σ e) (h.act hf hg σ e) := by
  apply (hf.cone hg h).comp_injective _ e
  simp only [cone_comp', act_fac]

end OAI.NumberTheory.Transcendence.Cell.Along

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{u}} {X X' : SFT S} {Y Y' : SFT T} {u : S ⟶ T}

namespace Cart

def actHom (x : Cart u X Y) (σ : S ⟶ S) (e : σ ≫ u = u) : X.X ⟶ X.X :=
  x.pb.lift x.hom (X.π ≫ σ) (by simp [e])

def act (x : Cart u X Y) (σ : S ⟶ S) (e : σ ≫ u = u) : Cart σ X X where
  hom := x.actHom σ e
  pb := by
    refine IsPullback.of_right ?_ (x.pb.lift_snd ..) x.pb
    rw [actHom, x.pb.lift_fst, e]
    exact x.pb

@[reassoc (attr := simp)] lemma act_hom (x : Cart u X Y) (σ : S ⟶ S) (e : σ ≫ u = u) :
    (x.act σ e).hom ≫ x.hom = x.hom :=
  x.pb.lift_fst ..

lemma Comm.act {x : Cart u X Y} {x' : Cart u X' Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : x.Comm x' a b) (σ : S ⟶ S) (e : σ ≫ u = u) :
    (x.act σ e).Comm (x'.act σ e) a a :=
  x'.pb.hom_ext (by simp [h.eq]) (by simp)

end Cart

def CartNat.act {J : Type*} [Category* J] {F : J ⥤ SFT S} {G : J ⥤ SFT T}
    (c : CartNat u F G) (σ : S ⟶ S) (e : σ ≫ u = u) : CartNat σ F F where
  app j := (c.app j).act σ e
  comm a := (c.comm a).act σ e

@[simp] lemma CartNat.act_app {J : Type*} [Category* J] {F : J ⥤ SFT S} {G : J ⥤ SFT T}
    (c : CartNat u F G) (σ : S ⟶ S) (e : σ ≫ u = u) (j : J) :
    (c.act σ e).app j = (c.app j).act σ e := rfl

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell.Along

variable {S T : Scheme.{u}} {X X' : SFT S} {Y Y' : SFT T} {u : S ⟶ T}

lemma act_singleCart (x : SFT.Cart u X Y) (σ : S ⟶ S) (e : σ ≫ u = u) :
    (isCart_singleCart x).act σ e = singleCart (x.act σ e) := by
  apply (isCart_singleCart x).hom_ext
  rw [IsCart.act_base]
  ext; simp [comp_f]

lemma act_pairCart {x : SFT.Cart u X Y} {x' : SFT.Cart u X' Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : x.Comm x' a b) (σ : S ⟶ S) (e : σ ≫ u = u) :
    (isCart_pairCart h).act σ e = pairCart _ _ _ _ (h.act σ e) := by
  have k := (isCart_singleCart x).act_cone (isCart_singleCart x')
    (comm_singleCart h) σ e
  simp only [act_singleCart] at k
  exact k

lemma act_cartAlong {J : Type*} [Category* J] {F : J ⥤ SFT S} {G : J ⥤ SFT T}
    (M : Cell J) (c : SFT.CartNat u F G) (σ : S ⟶ S) (e : σ ≫ u = u) :
    (M.isCart_cartAlong c).act σ e = M.cartAlong (c.act σ e) := by
  apply (M.isCart_cartAlong c).hom_ext
  rw [IsCart.act_base]
  ext i
  exact (M.cartAlong_base_spot c i).compare
    ((M.cartAlong_base_spot (c.act σ e) i).comp (M.cartAlong_base_spot c i)) (by simp) _

end OAI.NumberTheory.Transcendence.Cell.Along
