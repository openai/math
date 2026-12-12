module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-! # Products -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {G H K L : AGp S} {X : SFT S} {u : S ⟶ T}
variable {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'} {t : T.pt R}

/-! ### Trivial group -/

@[implicit_reducible] def trivialGp (S : Scheme.{0}) : AGp S where
  alg := SFT.base S
  grp s :=
    letI : Unique ((SFT.base S).pt s) := ⟨⟨SFT.basePt s⟩, fun _ => Subsingleton.elim ..⟩
    (Equiv.ofUnique _ Unit).addCommGroup
  naturality := by intros; apply Subsingleton.elim

instance : Subsingleton ((trivialGp S).pt s) :=
  inferInstanceAs <| Subsingleton ((SFT.base S).pt s)

instance : Subsingleton (G ⟶ trivialGp S) :=
  ⟨fun _ _ => Hom.ext (fun _ _ => Subsingleton.elim ..)⟩

instance : Subsingleton (trivialGp S ⟶ G) :=
  ⟨fun _ _ => Hom.ext (fun _ x => by rw [show x = 0 from Subsingleton.elim ..]; simp)⟩

def Cart.trivialCart (u : S ⟶ T) : Cart u (trivialGp S) (trivialGp T) where
  alg := .base u
  additive := fun _ _ _ => Subsingleton.elim ..

/-! ### Product -/

def prodPres (G H : AGp S) : Presentation (G.alg.prod H.alg) where
  fiber s := G.pt s × H.pt s
  coord s := (SFT.prodPtEquiv _ _ _).trans (.prodCongr (G.rawEquiv s).symm (H.rawEquiv s).symm)
  act φ h := (G.map φ h).prodMap (H.map φ h)
  naturality φ h x := Prod.ext (run_transferPt (SFT.fst ..) φ h x)
    (run_transferPt (SFT.snd ..) φ h x)

@[implicit_reducible] def prod (G H : AGp S) : AGp S where
  alg := G.alg.prod H.alg
  __ := (prodPres G H).obj

lemma prod_alg : (G.prod H).alg = G.alg.prod H.alg := rfl

def prodPtEquiv (G H : AGp S) (s : S.pt R) : (G.prod H).pt s ≃+ G.pt s × H.pt s :=
  (prodPres G H).equiv s

def fst (G H : AGp S) : G.prod H ⟶ G :=
  ofAlg _ _ (SFT.fst ..) (fun s x y => congrArg Prod.fst (map_add (prodPtEquiv G H s) x y))

def snd (G H : AGp S) : G.prod H ⟶ H :=
  ofAlg _ _ (SFT.snd ..) (fun s x y => congrArg Prod.snd (map_add (prodPtEquiv G H s) x y))

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma fst_alg : (G.fst H).alg = SFT.fst _ _ := by simp [fst]

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma snd_alg : (G.snd H).alg = SFT.snd _ _ := by simp [snd]

lemma prodPtEquiv_apply (z : (G.prod H).pt s) :
    prodPtEquiv G H s z = ((fst _ _).pt s z, (snd _ _).pt s z) := rfl

lemma prod_pt_ext {x y : (G.prod H).pt s}
    (h : (fst _ _).pt s x = (fst _ _).pt s y)
    (k : (snd _ _).pt s x = (snd _ _).pt s y) : x = y :=
  (prodPtEquiv G H s).injective (Prod.ext h k)

lemma run_fst (z : (G.prod H).pt s) :
    G.run (SFT.fst _ _) ((G.prod H).rawEquiv _ z) = (fst _ _).pt s z := rfl

lemma run_snd (z : (G.prod H).pt s) :
    H.run (SFT.snd _ _) ((G.prod H).rawEquiv _ z) = (snd _ _).pt s z := rfl

def pairPt (x : G.pt s) (y : H.pt s) : (G.prod H).pt s :=
  (prodPtEquiv G H s).symm (x,y)

lemma raw_pairPt (x : G.pt s) (y : H.pt s) :
    (G.prod H).rawEquiv _ (pairPt x y) =
      SFT.pairPt (G.rawEquiv _ x) (H.rawEquiv _ y) := rfl

@[simp] lemma prodPtEquiv_pairPt (x : G.pt s) (y : H.pt s) :
    prodPtEquiv G H s (pairPt x y) = (x,y) :=
  (prodPtEquiv G H s).apply_symm_apply _

@[simp] lemma fst_pairPt (x : G.pt s) (y : H.pt s) :
    (fst _ _).pt s (pairPt x y) = x :=
  congrArg Prod.fst (prodPtEquiv_pairPt ..)

@[simp] lemma snd_pairPt (x : G.pt s) (y : H.pt s) :
    (snd _ _).pt s (pairPt x y) = y :=
  congrArg Prod.snd (prodPtEquiv_pairPt ..)

@[simp] lemma pairPt_fst_snd (z : (G.prod H).pt s) :
    pairPt ((fst _ _).pt s z) ((snd _ _).pt s z) = z :=
  (prodPtEquiv G H s).symm_apply_apply _

@[simp] lemma map_pairPt (φ : R →+* R') (h : s.map φ = s') (x : G.pt s) (y : H.pt s) :
    (G.prod H).map φ h (pairPt x y) = pairPt (G.map φ h x) (H.map φ h y) := by
  apply prod_pt_ext <;> simp

@[simp] lemma pairPt_zero : pairPt (0 : G.pt s) (0 : H.pt s) = 0 := by
  apply prod_pt_ext <;> simp

lemma pairPt_add (x x' : G.pt s) (y y' : H.pt s) :
    pairPt (x + x') (y + y') = pairPt x y + pairPt x' y' := by
  apply prod_pt_ext <;> simp

lemma run_pair (f : X ⟶ G.alg) (g : X ⟶ H.alg) (x : X.pt s) :
    (G.prod H).run (SFT.pair f g) x = pairPt (G.run f x) (H.run g x) :=
  (G.prod H).rawEquiv s |>.injective (by rw [raw_run, SFT.pair_pt, raw_pairPt, raw_run, raw_run])

lemma prod_ext {f g : G ⟶ H.prod K}
    (h : f ≫ fst _ _ = g ≫ fst _ _) (k : f ≫ snd _ _ = g ≫ snd _ _) : f = g :=
  Hom.ext fun _ x => prod_pt_ext (congr_pt h x) (congr_pt k x)

def pair (f : G ⟶ H) (g : G ⟶ K) : G ⟶ H.prod K where
  pt s := (prodPtEquiv H K s).symm.toAddMonoidHom.comp ((f.pt s).prod (g.pt s))
  naturality φ h x := by
    change pairPt (f.pt _ _) (g.pt _ _) = (H.prod K).map φ h (pairPt (f.pt _ x) (g.pt _ x))
    simp

@[simp] lemma pair_pt (f : G ⟶ H) (g : G ⟶ K) (x : G.pt s) :
    (pair f g).pt s x = pairPt (f.pt s x) (g.pt s x) := rfl

@[simp] lemma pair_alg (f : G ⟶ H) (g : G ⟶ K) :
    (pair f g).alg = SFT.pair f.alg g.alg := by
  apply (H.prod K).run_ext
  intros; simp [run_pair]

@[reassoc (attr := simp)] lemma pair_fst (f : G ⟶ H) (g : G ⟶ K) :
    pair f g ≫ fst _ _ = f :=
  Hom.ext fun _ _ => fst_pairPt ..

@[reassoc (attr := simp)] lemma pair_snd (f : G ⟶ H) (g : G ⟶ K) :
    pair f g ≫ snd _ _ = g :=
  Hom.ext fun _ _ => snd_pairPt ..

@[simp] lemma pair_fst_snd : pair (fst G H) (snd G H) = 𝟙 _ :=
  Hom.ext fun _ _ => pairPt_fst_snd _

lemma comp_pair (f : G ⟶ H) (g : H ⟶ K) (h : H ⟶ L) :
    f ≫ pair g h = pair (f ≫ g) (f ≫ h) := rfl

@[simp] lemma pair_zero : pair (0 : G ⟶ H) (0 : G ⟶ K) = 0 :=
  Hom.ext fun _ _ => pairPt_zero

/-! ### Biproduct identities -/

def inl (G H : AGp S) : G ⟶ G.prod H := pair (𝟙 G) 0
def inr (G H : AGp S) : H ⟶ G.prod H := pair 0 (𝟙 H)

@[simp] lemma inl_pt (x : G.pt s) : (inl G H).pt s x = pairPt x 0 := rfl
@[simp] lemma inr_pt (x : H.pt s) : (inr G H).pt s x = pairPt 0 x := rfl

@[reassoc (attr := simp)] lemma inl_fst : inl G H ≫ fst _ _ = 𝟙 _ := pair_fst ..
@[reassoc (attr := simp)] lemma inl_snd : inl G H ≫ snd _ _ = 0 := pair_snd ..
@[reassoc (attr := simp)] lemma inr_fst : inr G H ≫ fst _ _ = 0 := pair_fst ..
@[reassoc (attr := simp)] lemma inr_snd : inr G H ≫ snd _ _ = 𝟙 _ := pair_snd ..

lemma prod_total : fst G H ≫ inl G H + snd G H ≫ inr G H = 𝟙 _ := by
  apply prod_ext <;> simp

lemma coprod_ext {f g : G.prod H ⟶ K}
    (h : inl _ _ ≫ f = inl _ _ ≫ g) (k : inr _ _ ≫ f = inr _ _ ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← prod_total]
  simp [h,k]

def copair (f : G ⟶ K) (g : H ⟶ K) : G.prod H ⟶ K :=
  fst _ _ ≫ f + snd _ _ ≫ g

@[simp] lemma copair_pt (f : G ⟶ K) (g : H ⟶ K) (x : (G.prod H).pt s) :
    (copair f g).pt s x = f.pt s ((fst _ _).pt s x) + g.pt s ((snd _ _).pt s x) := rfl

@[reassoc (attr := simp)] lemma inl_copair (f : G ⟶ K) (g : H ⟶ K) :
    inl _ _ ≫ copair f g = f := by simp [copair]

@[reassoc (attr := simp)] lemma inr_copair (f : G ⟶ K) (g : H ⟶ K) :
    inr _ _ ≫ copair f g = g := by simp [copair]

@[reassoc] lemma pair_copair (a : L ⟶ G) (b : L ⟶ H) (f : G ⟶ K) (g : H ⟶ K) :
    pair a b ≫ copair f g = a ≫ f + b ≫ g := by simp [copair]

def prodMap (f : G ⟶ H) (g : K ⟶ L) : G.prod K ⟶ H.prod L :=
  pair (fst _ _ ≫ f) (snd _ _ ≫ g)

@[simp] lemma prodMap_pt (f : G ⟶ H) (g : K ⟶ L) (x : (G.prod K).pt s) :
    (prodMap f g).pt s x = pairPt (f.pt s ((fst _ _).pt s x)) (g.pt s ((snd _ _).pt s x)) := rfl

@[simp] lemma prodMap_alg (f : G ⟶ H) (g : K ⟶ L) :
    (prodMap f g).alg = SFT.prodMap f.alg g.alg := by simp [prodMap, SFT.prodMap]

@[reassoc (attr := simp)] lemma prodMap_fst (f : G ⟶ H) (g : K ⟶ L) :
    prodMap f g ≫ fst _ _ = fst _ _ ≫ f :=
  pair_fst ..

@[reassoc (attr := simp)] lemma prodMap_snd (f : G ⟶ H) (g : K ⟶ L) :
    prodMap f g ≫ snd _ _ = snd _ _ ≫ g :=
  pair_snd ..

@[reassoc (attr := simp)] lemma inl_prodMap (f : G ⟶ H) (g : K ⟶ L) :
    inl _ _ ≫ prodMap f g = f ≫ inl _ _ := by
  apply prod_ext <;> simp

@[reassoc (attr := simp)] lemma inr_prodMap (f : G ⟶ H) (g : K ⟶ L) :
    inr _ _ ≫ prodMap f g = g ≫ inr _ _ := by
  apply prod_ext <;> simp

@[simp] lemma prodMap_id : prodMap (𝟙 G) (𝟙 H) = 𝟙 _ := by
  apply prod_ext <;> simp

@[reassoc] lemma prodMap_comp {M N : AGp S} (f : G ⟶ H) (g : K ⟶ L)
    (f' : H ⟶ M) (g' : L ⟶ N) :
    prodMap f g ≫ prodMap f' g' = prodMap (f ≫ f') (g ≫ g') := by
  apply prod_ext <;> simp

@[simps] def prodIso (f : G ≅ H) (g : K ≅ L) : G.prod K ≅ H.prod L where
  hom := prodMap f.hom g.hom
  inv := prodMap f.inv g.inv
  hom_inv_id := by simp [prodMap_comp]
  inv_hom_id := by simp [prodMap_comp]

instance (f : G ⟶ H) (g : K ⟶ L) [IsIso f] [IsIso g] : IsIso (prodMap f g) :=
  (prodIso (asIso f) (asIso g)).isIso_hom

/-! ### Products and base change -/

namespace Cart
variable {G' H' K' L' : AGp T}

private lemma prod_raw (a : Cart u G G') (b : Cart u H H') (e : u.pt s = t)
    (x : (G.prod H).pt s) :
    cartRaw (G.prod H) (G'.prod H') (a.alg.prod b.alg) e x =
      pairPt (a.pt e ((fst _ _).pt s x)) (b.pt e ((snd _ _).pt s x)) := by
  subst t
  apply ((G'.prod H').rawEquiv _).injective
  change (a.alg.prod b.alg).pt ((G.prod H).rawEquiv _ x) = _
  rw [SFT.Cart.prod_pt, raw_pairPt, pt_raw, pt_raw]
  rfl

def prod (a : Cart u G G') (b : Cart u H H') :
    Cart u (G.prod H) (G'.prod H') where
  alg := a.alg.prod b.alg
  additive := by intro R _ s t e x y; simp [prod_raw, pairPt_add]

@[simp] lemma prod_alg (a : Cart u G G') (b : Cart u H H') :
    (a.prod b).alg = a.alg.prod b.alg := rfl

@[simp] lemma prod_pt (a : Cart u G G') (b : Cart u H H') (e : u.pt s = t)
    (x : (G.prod H).pt s) :
    (a.prod b).pt e x =
      pairPt (a.pt e ((fst _ _).pt s x)) (b.pt e ((snd _ _).pt s x)) :=
  prod_raw ..

lemma comm_fst (a : Cart u G G') (b : Cart u H H') :
    (a.prod b).Comm a (fst _ _) (fst _ _) := by
  apply comm_of_pt; intros; simp

lemma comm_snd (a : Cart u G G') (b : Cart u H H') :
    (a.prod b).Comm b (snd _ _) (snd _ _) := by
  apply comm_of_pt; intros; simp

lemma comm_inl (a : Cart u G G') (b : Cart u H H') :
    a.Comm (a.prod b) (inl _ _) (inl _ _) := by
  apply comm_of_pt; intros; simp

lemma comm_inr (a : Cart u G G') (b : Cart u H H') :
    b.Comm (a.prod b) (inr _ _) (inr _ _) := by
  apply comm_of_pt; intros; simp

variable {a : Cart u G G'} {b : Cart u H H'} {c : Cart u K K'} {d : Cart u L L'}

lemma Comm.pair {f : G ⟶ H} {g : G ⟶ K} {f' : G' ⟶ H'} {g' : G' ⟶ K'}
    (h : a.Comm b f f') (k : a.Comm c g g') :
    a.Comm (b.prod c) (pair f g) (pair f' g') := by
  apply comm_of_pt; intros; simp [h.pt, k.pt]

lemma Comm.copair {f : G ⟶ K} {g : H ⟶ K} {f' : G' ⟶ K'} {g' : H' ⟶ K'}
    (h : a.Comm c f f') (k : b.Comm c g g') :
    (a.prod b).Comm c (copair f g) (copair f' g') :=
  ((a.comm_fst b).comp h).add ((a.comm_snd b).comp k)

end Cart

end OAI.NumberTheory.Transcendence.AGp
