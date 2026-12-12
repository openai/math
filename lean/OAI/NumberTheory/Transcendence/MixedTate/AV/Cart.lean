module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget

/-!
# Base change for commutative algebraic groups

Interface via Cartesian arrows, parallel to `Geo.Point.Cart`. These
are particularly convenient for fields of definition (spreading,
descent) and changing the point of a base.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T U : Scheme.{0}} {G H K : AGp S} {G' H' K' : AGp T} {G'' H'' : AGp U}
variable {u : S ⟶ T} {v : T ⟶ U}
variable {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {t : T.pt R}

/-- The equivalence of point sets induced by a Cartesian arrow. -/
def cartRaw (G : AGp S) (G' : AGp T) (a : SFT.Cart u G.alg G'.alg) (e : u.pt s = t) :
    G.pt s ≃ G'.pt t :=
  G.rawEquiv s |>.trans (a.ptEquiv' e) |>.trans (G'.rawEquiv t).symm

lemma cartRaw_val (a : SFT.Cart u G.alg G'.alg) (e : u.pt s = t) (x : G.pt s) :
    (cartRaw G G' a e x).val = a.hom.pt x.val := rfl

def CartAdditive (G : AGp S) (G' : AGp T) (a : SFT.Cart u G.alg G'.alg) : Prop :=
  ∀ {R : Type} [CommRing R] {s : S.pt R} {t : T.pt R} (e : u.pt s = t) (x y : G.pt s),
    cartRaw G G' a e (x + y) = cartRaw G G' a e x + cartRaw G G' a e y

/-- Cartesian arrow respecting addition. -/
@[ext]
structure Cart (u : S ⟶ T) (G : AGp S) (G' : AGp T) where
  alg : SFT.Cart u G.alg G'.alg
  additive : CartAdditive G G' alg

namespace Cart

def pt (a : Cart u G G') (e : u.pt s = t) : G.pt s ≃+ G'.pt t where
  toEquiv := cartRaw G G' a.alg e
  map_add' := a.additive e

lemma pt_val (a : Cart u G G') (e : u.pt s = t) (x : G.pt s) :
    (a.pt e x).val = a.alg.hom.pt x.val := rfl

lemma pt_raw (a : Cart u G G') (x : G.pt s) :
    G'.rawEquiv _ (a.pt rfl x) = a.alg.pt (G.rawEquiv _ x) := rfl

lemma pt_map (a : Cart u G G')
    {s' : S.pt R'} {t' : T.pt R'} (e : u.pt s = t) (e' : u.pt s' = t')
    (φ : R →+* R') (hs : s.map φ = s') (ht : t.map φ = t') (x : G.pt s) :
    a.pt e' (G.map φ hs x) = G'.map φ ht (a.pt e x) :=
  AGp.pt.ext (Scheme.pt.pt_map ..)

/-- Two maps commute via Cartesian arrows. -/
def Comm (a : Cart u G G') (b : Cart u H H') (f : G ⟶ H) (g : G' ⟶ H') : Prop :=
  a.alg.Comm b.alg f.alg g.alg

variable {a : Cart u G G'} {b : Cart u H H'} {c : Cart u K K'} {f : G ⟶ H} {g : G' ⟶ H'}

lemma Comm.alg (h : a.Comm b f g) : a.alg.Comm b.alg f.alg g.alg := h

lemma Comm.pt (h : a.Comm b f g) (e : u.pt s = t) (x : G.pt s) :
    b.pt e (f.pt _ x) = g.pt _ (a.pt e x) := by
  apply AGp.pt.ext
  rw [pt_val, ← alg_val, ← alg_val, pt_val, ← Scheme.pt.pt_comp,
    ← Scheme.pt.pt_comp, h.alg.eq]

lemma Comm.symm_pt (h : a.Comm b f g) (e : u.pt s = t) (x : G'.pt t) :
    (b.pt e).symm (g.pt _ x) = f.pt _ ((a.pt e).symm x) := by
  apply (b.pt e).injective
  simp [h.pt]

lemma comm_of_pt
    (h : ∀ {R : Type} [CommRing R] {s : S.pt R} (x : G.pt s),
      b.pt rfl (f.pt _ x) = g.pt _ (a.pt rfl x)) : a.Comm b f g := by
  apply Scheme.Hom.ext_pt
  intro R _ x
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  simpa only [pt_val, ← alg_val, val_mkPt] using
    congrArg AGp.pt.val (h (G.mkPt x rfl))

lemma Comm.unique {f₁ : G ⟶ H} (h : a.Comm b f g) (k : a.Comm b f₁ g) :
    f = f₁ := alg_injective (h.alg.unique k.alg)

lemma comm_id (a : Cart u G G') : a.Comm a (𝟙 _) (𝟙 _) :=
  comm_of_pt (fun _ => rfl)

lemma Comm.comp {f' : H ⟶ K} {g' : H' ⟶ K'} (h : a.Comm b f g) (k : b.Comm c f' g') :
    a.Comm c (f ≫ f') (g ≫ g') := by
  apply comm_of_pt
  intros; simp [k.pt, h.pt]

lemma comm_zero (a : Cart u G G') (b : Cart u H H') : a.Comm b 0 0 := by
  apply comm_of_pt
  intros; simp

lemma Comm.add {f' : G ⟶ H} {g' : G' ⟶ H'} (h : a.Comm b f g) (k : a.Comm b f' g') :
    a.Comm b (f + f') (g + g') := by
  apply comm_of_pt
  intros; simp [h.pt, k.pt]

lemma Comm.neg (h : a.Comm b f g) : a.Comm b (-f) (-g) := by
  apply comm_of_pt
  intros; simp [h.pt]

lemma isAdditive_of_comm
    {p : G.alg ⟶ H.alg} (h : a.alg.Comm b.alg p g.alg) :
    IsAdditive G H p := by
  intro R _ s x y
  have eq (z : G.pt s) :
      b.pt rfl (act G H p s z) = g.pt _ (a.pt rfl z) := by
    apply AGp.pt.ext
    rw [pt_val, act_val, ← alg_val, pt_val, ← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, h.eq]
  apply (b.pt rfl).injective
  simp [eq]

/-- Unique compatible lift. -/
def liftMap (a : Cart u G G') (b : Cart u H H') (g : G' ⟶ H') : G ⟶ H :=
  ofAlg _ _ (a.alg.liftMap b.alg g.alg)
    (isAdditive_of_comm (a.alg.comm_liftMap b.alg g.alg))

@[simp] lemma liftMap_alg (a : Cart u G G') (b : Cart u H H') (g : G' ⟶ H') :
    (a.liftMap b g).alg = a.alg.liftMap b.alg g.alg := by
  unfold liftMap
  exact ofAlg_alg _ _

lemma comm_liftMap (a : Cart u G G') (b : Cart u H H') (g : G' ⟶ H') :
    a.Comm b (a.liftMap b g) g := by
  rw [Comm, liftMap_alg]
  exact a.alg.comm_liftMap b.alg _

lemma Comm.liftMap_eq (h : a.Comm b f g) : a.liftMap b g = f :=
  (a.comm_liftMap b g).unique h

@[simp] lemma pt_liftMap (a : Cart u G G') (b : Cart u H H') (g : G' ⟶ H')
    (e : u.pt s = t) (x : G.pt s) :
    b.pt e ((a.liftMap b g).pt s x) = g.pt t (a.pt e x) :=
  (a.comm_liftMap b g).pt e x

@[simp] lemma liftMap_id (a : Cart u G G') :
    a.liftMap a (𝟙 _) = 𝟙 _ := a.comm_id.liftMap_eq

@[reassoc] lemma liftMap_comp (a : Cart u G G') (b : Cart u H H') (c : Cart u K K')
    (g : G' ⟶ H') (g' : H' ⟶ K') :
    a.liftMap b g ≫ b.liftMap c g' = a.liftMap c (g ≫ g') :=
  ((a.comm_liftMap b g).comp (b.comm_liftMap c g')).liftMap_eq.symm

@[simp] lemma liftMap_zero (a : Cart u G G') (b : Cart u H H') : a.liftMap b 0 = 0 :=
  (a.comm_zero b).liftMap_eq

@[simp] lemma liftMap_add (a : Cart u G G') (b : Cart u H H') (g g' : G' ⟶ H') :
    a.liftMap b (g + g') = a.liftMap b g + a.liftMap b g' :=
  ((a.comm_liftMap b g).add (a.comm_liftMap b g')).liftMap_eq

@[simps]
def liftHom (a : Cart u G G') (b : Cart u H H') : (G' ⟶ H') →+ (G ⟶ H) where
  toFun := a.liftMap b
  map_zero' := liftMap_zero ..
  map_add' := liftMap_add _ _

def liftEnd (a : Cart u G G') : G'.End →+* G.End where
  __ := a.liftHom a
  map_one' := a.liftMap_id
  map_mul' _ _ := (a.liftMap_comp a a ..).symm

@[simp] lemma liftEnd_apply (a : Cart u G G') (g : G'.End) :
    a.liftEnd g = a.liftMap a g := rfl

@[simps] def liftIso (a : Cart u G G') (b : Cart u H H') (e : G' ≅ H') : G ≅ H where
  hom := a.liftMap b e.hom
  inv := b.liftMap a e.inv
  hom_inv_id := by rw [liftMap_comp, e.hom_inv_id, liftMap_id]
  inv_hom_id := by rw [liftMap_comp, e.inv_hom_id, liftMap_id]

instance (a : Cart u G G') (b : Cart u H H') (g : G' ⟶ H') [IsIso g] :
    IsIso (a.liftMap b g) :=
  (a.liftIso b (asIso g)).isIso_hom

def iso (a : Cart u G G') (b : Cart u H G') : G ≅ H :=
  a.liftIso b (Iso.refl _)

lemma comm_iso (a : Cart u G G') (b : Cart u H G') :
    a.Comm b (a.iso b).hom (𝟙 _) :=
  a.comm_liftMap b (𝟙 _)

@[simp] lemma pt_iso (a : Cart u G G') (b : Cart u H G') (e : u.pt s = t) (x : G.pt s) :
    b.pt e ((a.iso b).hom.pt s x) = a.pt e x :=
  (a.comm_iso b).pt e x

def cast (a : Cart u G G') {u' : S ⟶ T} (w : u = u') : Cart u' G G' where
  alg := a.alg.cast w
  additive := by subst u'; exact a.additive

@[simp] lemma cast_alg (a : Cart u G G') {u' : S ⟶ T} (w : u = u') :
    (a.cast w).alg = a.alg.cast w := rfl

@[simp] lemma cast_pt (a : Cart u G G') {u' : S ⟶ T} (w : u = u') (e : u'.pt s = t) :
    (a.cast w).pt e = a.pt (by rw [w]; exact e) := by
  subst u'; rfl

lemma Comm.cast (h : a.Comm b f g) {u' : S ⟶ T} (w : u = u') :
    (a.cast w).Comm (b.cast w) f g := by
  subst u'; exact h

def comp (a : Cart u G G') (a' : Cart v G' G'') : Cart (u ≫ v) G G'' where
  alg := a.alg.comp a'.alg
  additive := by
    intro R _ s t e x y
    rw [Scheme.pt.pt_comp] at e
    have h (x : G.pt s) :
        cartRaw G G'' (a.alg.comp a'.alg) (by simpa using e) x =
          a'.pt e (a.pt rfl x) :=
      AGp.pt.ext (Scheme.pt.pt_comp ..)
    simp only [h, map_add]

@[simp] lemma comp_alg (a : Cart u G G') (a' : Cart v G' G'') :
    (a.comp a').alg = a.alg.comp a'.alg := rfl

lemma comp_pt (a : Cart u G G') (a' : Cart v G' G'') {t' : U.pt R}
    (e : u.pt s = t) (e' : v.pt t = t') (x : G.pt s) :
    (a.comp a').pt (by simpa only [Scheme.pt.pt_comp, e] using e') x = a'.pt e' (a.pt e x) :=
  AGp.pt.ext (Scheme.pt.pt_comp ..)

lemma Comm.trans {a' : Cart v G' G''} {b' : Cart v H' H''} {g' : G'' ⟶ H''}
    (h : a.Comm b f g) (h' : a'.Comm b' g g') :
    (a.comp a').Comm (b.comp b') f g' :=
  h.alg.trans h'.alg

def id (G : AGp S) : Cart (𝟙 S) G G where
  alg := .id _
  additive := by
    intro R _ s t e x y
    obtain rfl : s = t := (Scheme.pt.pt_id _).symm.trans e
    have h (x : G.pt s) : cartRaw G G (.id _) (Scheme.pt.pt_id _) x = x :=
      AGp.pt.ext (Scheme.pt.pt_id _)
    simp only [h]

@[simp] lemma id_alg : (id G).alg = .id _ := rfl

@[simp] lemma id_pt (x : G.pt s) : (id G).pt (Scheme.pt.pt_id _) x = x :=
  AGp.pt.ext (Scheme.pt.pt_id _)

lemma comm_refl (f : G ⟶ H) : (id G).Comm (id H) f f :=
  SFT.Cart.comm_refl _

def ofIso (i : G ≅ H) : Cart (𝟙 S) G H where
  alg := .ofIso (isoAlg i)
  additive := by
    intro R _ s t e x y
    obtain rfl : s = t := (Scheme.pt.pt_id _).symm.trans e
    have h (x : G.pt s) :
        cartRaw G H (.ofIso (isoAlg i)) (Scheme.pt.pt_id _) x = i.hom.pt _ x :=
      AGp.pt.ext (alg_val ..)
    simp only [h, map_add]

@[simp] lemma ofIso_pt (i : G ≅ H) (x : G.pt s) :
    (ofIso i).pt (Scheme.pt.pt_id _) x = i.hom.pt _ x :=
  AGp.pt.ext (alg_val ..)

end Cart

/-! ### Existence of base changes -/

section
variable {X : SFT S} (G' : AGp T) (a : SFT.Cart u X G'.alg)

def presentAlong : Presentation X where
  fiber s := G'.pt (u.pt s)
  coord s := (a.ptEquiv s).trans (G'.rawEquiv _).symm
  act φ h := G'.map φ (by rw [← Scheme.pt.pt_map, h])
  naturality := by
    intro R R' _ _ s s' φ h x
    change (G'.rawEquiv _).symm (a.pt (transferPt X φ h x)) =
      G'.map φ _ ((G'.rawEquiv _).symm (a.pt x))
    apply pt.ext
    exact Scheme.pt.pt_map ..

@[implicit_reducible] def pullAlong : AGp S where
  alg := X
  __ := (presentAlong G' a).obj

def cartAlong : Cart u (pullAlong G' a) G' where
  alg := a
  additive := by
    intro R _ s t h x y
    subst t
    exact map_add ((presentAlong G' a).equiv s) x y
end

/-- Base change. The underlying scheme is `G'.alg.baseChange u`. -/
@[implicit_reducible]
def baseChange (G' : AGp T) (u : S ⟶ T) : AGp S :=
  pullAlong G' (G'.alg.cart u)

def cart (G' : AGp T) (u : S ⟶ T) : Cart u (G'.baseChange u) G' :=
  cartAlong G' _

lemma baseChange_obj : (G'.baseChange u).alg = G'.alg.baseChange u := rfl

lemma cart_alg : (G'.cart u).alg = G'.alg.cart u := rfl

def Hom.baseChange (f : G' ⟶ H') (u : S ⟶ T) : G'.baseChange u ⟶ H'.baseChange u :=
  (G'.cart u).liftMap (H'.cart u) f

lemma baseChange_alg (f : G' ⟶ H') (u : S ⟶ T) :
    (f.baseChange u).alg = f.alg.baseChange u :=
  Cart.liftMap_alg (G'.cart u) (H'.cart u) f

lemma comm_baseChange (f : G' ⟶ H') (u : S ⟶ T) :
    (G'.cart u).Comm (H'.cart u) (f.baseChange u) f :=
  Cart.comm_liftMap ..

@[simp] lemma pt_baseChange (f : G' ⟶ H') (e : u.pt s = t) (x : (G'.baseChange u).pt s) :
    (H'.cart u).pt e ((f.baseChange u).pt s x) = f.pt t ((G'.cart u).pt e x) :=
  (comm_baseChange f u).pt e x

@[simp] lemma baseChange_id : Hom.baseChange (𝟙 G') u = 𝟙 _ :=
  (G'.cart u).liftMap_id

@[simp] lemma baseChange_comp (f : G' ⟶ H') (g : H' ⟶ K') (u : S ⟶ T) :
    (f ≫ g).baseChange u = f.baseChange u ≫ g.baseChange u :=
  ((G'.cart u).liftMap_comp (H'.cart u) (K'.cart u) f g).symm

@[simp] lemma baseChange_zero : Hom.baseChange (0 : G' ⟶ H') u = 0 :=
  Cart.liftMap_zero ..

@[simp] lemma baseChange_add (f g : G' ⟶ H') (u : S ⟶ T) :
    (f + g).baseChange u = f.baseChange u + g.baseChange u :=
  Cart.liftMap_add ..

@[simps] def baseChangeFunctor (u : S ⟶ T) : AGp T ⥤ AGp S where
  obj G' := G'.baseChange u
  map f := f.baseChange u
  map_id _ := baseChange_id
  map_comp _ _ := baseChange_comp ..

instance (f : G' ⟶ H') (u : S ⟶ T) [IsIso f] : IsIso (f.baseChange u) :=
  inferInstanceAs <| IsIso ((baseChangeFunctor u).map f)

end OAI.NumberTheory.Transcendence.AGp
