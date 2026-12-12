module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda

/-!
# Algebraicity in AGp

* `f.alg` is the underlying algebraic map.
* `G.zeroHom`, `G.addHom`, `G.negHom`: the group structure is algebraic.
* API for maps into a group: `G.run`, `G.ofPt`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K : AGp S} {X Y : SFT S}
variable {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'}

/-! ### Maps into a group -/

/-- Apply an algebraic map into `G`. -/
def run (G : AGp S) (f : X ⟶ G.alg) (x : X.pt s) : G.pt s :=
  (G.rawEquiv s).symm (f.pt x)

lemma raw_run (f : X ⟶ G.alg) (x : X.pt s) : G.rawEquiv s (G.run f x) = f.pt x := rfl

lemma val_run (f : X ⟶ G.alg) (x : X.pt s) : (G.run f x).val = f.hom.pt x.val := rfl

@[simp] lemma run_id (x : G.alg.pt s) :
    G.run (𝟙 _) x = (G.rawEquiv s).symm x := by
  unfold run
  rw [SFT.pt_id]

@[simp] lemma run_comp (f : X ⟶ Y) (g : Y ⟶ G.alg) (x : X.pt s) :
    G.run (f ≫ g) x = G.run g (f.pt x) := by simp [run]

@[simp] lemma run_map (f : X ⟶ G.alg) (x : X.pt s) (φ : R →+* R') :
    G.run f (x.map φ) = G.map φ rfl (G.run f x) :=
  pt.ext (Scheme.pt.pt_map ..)

lemma run_transferPt (f : X ⟶ G.alg) (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) :
    G.run f (transferPt X φ h x) = G.map φ h (G.run f x) :=
  pt.ext (Scheme.pt.pt_map ..)

lemma run_ext_local (G : AGp S) {f g : X ⟶ G.alg}
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (x : X.pt s),
      G.run f x = G.run g x) : f = g :=
  SFT.Hom.ext_local_pt _ _ (fun x => h x)

lemma run_ext (G : AGp S) {f g : X ⟶ G.alg}
    (h : ∀ {R : Type} [CommRing R] {s : S.pt R} (x : X.pt s),
      G.run f x = G.run g x) : f = g :=
  G.run_ext_local (fun x => h x)

section
variable (G : AGp S)
  (F : ∀ {R : Type} [CommRing R] {s : S.pt R}, X.pt s → G.pt s)
  (h : ∀ {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R}
    (x : X.pt s) (φ : R →+* R'), F (x.map φ) = G.map φ rfl (F x))
include h

/-- Construct an algebraic map into `G`. -/
@[irreducible]
def ofPt : X ⟶ G.alg :=
  SFT.Hom.ofPt (fun x => G.rawEquiv _ (F x)) (fun x φ => h x φ)

@[simp] lemma ofPt_pt (x : X.pt s) :
    (G.ofPt @F @h).pt x = G.rawEquiv _ (F x) := by
  unfold ofPt
  exact SFT.Hom.ofPt_pt _ _ x

@[simp] lemma run_ofPt (x : X.pt s) :
    G.run (G.ofPt @F @h) x = F x := by simp [run]
end

lemma map_rawEquiv (x : G.pt s) (φ : R →+* R') :
    (G.rawEquiv _ x).map φ = G.rawEquiv _ (G.map φ rfl x) := rfl

lemma symm_rawEquiv_map (x : G.alg.pt s) (φ : R →+* R') :
    (G.rawEquiv _).symm (x.map φ) = G.map φ rfl ((G.rawEquiv _).symm x) := rfl

/-! ### Algebraic homomorphisms -/

/-- Underlying algebraic map. -/
def Hom.alg (f : G ⟶ H) : G.alg ⟶ H.alg :=
  H.ofPt (fun x => f.pt _ ((G.rawEquiv _).symm x))
    (by intros; rw [symm_rawEquiv_map, f.naturality])

@[simp] lemma alg_pt (f : G ⟶ H) (x : G.alg.pt s) :
    f.alg.pt x = H.rawEquiv _ (f.pt _ ((G.rawEquiv _).symm x)) := by rw [Hom.alg, ofPt_pt]

@[simp] lemma run_alg (f : G ⟶ H) (x : G.alg.pt s) :
    H.run f.alg x = f.pt _ ((G.rawEquiv _).symm x) := by rw [Hom.alg, run_ofPt]

@[simp] lemma alg_val (f : G ⟶ H) (x : G.pt s) :
    f.alg.hom.pt x.val = (f.pt s x).val := by
  simpa only [val_run, rawEquiv_val, Equiv.symm_apply_apply] using
    congrArg pt.val (run_alg f (G.rawEquiv _ x))

lemma run_comp_alg (k : X ⟶ G.alg) (f : G ⟶ H) (x : X.pt s) :
    H.run (k ≫ f.alg) x = f.pt _ (G.run k x) := by
  rw [run_comp, run_alg]
  rfl

lemma alg_injective : Function.Injective (Hom.alg : (G ⟶ H) → _) := by
  intro f g h
  apply Hom.ext
  intro R _ s x
  apply pt.ext
  rw [← alg_val, ← alg_val, h]

lemma Hom.ext_local {f g : G ⟶ H}
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) (x : G.pt s),
      f.pt s x = g.pt s x) : f = g := by
  apply alg_injective
  apply H.run_ext_local
  intros
  rw [run_alg, run_alg, h]

@[simp] lemma id_alg : (𝟙 G : G ⟶ G).alg = 𝟙 _ := by
  apply G.run_ext
  intros; simp

@[simp] lemma comp_alg (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).alg = f.alg ≫ g.alg := by
  apply K.run_ext
  intros; simp

/-- Forget the group structure. -/
@[simps] def toSFT (S : Scheme.{0}) : AGp S ⥤ SFT S where
  obj := alg
  map := Hom.alg
  map_id _ := id_alg
  map_comp := comp_alg

instance : (toSFT S).Faithful := ⟨fun h => alg_injective h⟩

/-- Underlying isomorphism. -/
def isoAlg (e : G ≅ H) : G.alg ≅ H.alg where
  hom := e.hom.alg
  inv := e.inv.alg
  hom_inv_id := by rw [← comp_alg, e.hom_inv_id, id_alg]
  inv_hom_id := by rw [← comp_alg, e.inv_hom_id, id_alg]

instance (f : G ⟶ H) [IsIso f] : IsIso f.alg :=
  (isoAlg (asIso f)).isIso_hom

lemma isIso_of_alg (f : G ⟶ H) [IsIso f.alg] : IsIso f := by
  apply isIso_of_bijective_pt
  intro R _ s
  have h : (f.pt s : G.pt s → H.pt s) =
      (H.rawEquiv s).symm ∘ f.alg.pt ∘ G.rawEquiv s := by ext1; simp
  rw [h]
  exact (H.rawEquiv s).symm.bijective.comp
    (f.alg.pt_bijective.comp (G.rawEquiv s).bijective)

instance : (toSFT S).ReflectsIsomorphisms :=
  ⟨fun f h => @isIso_of_alg _ _ _ f h⟩

/-- Map induced by an algebraic map on the group point types. -/
def act (G H : AGp S) (f : G.alg ⟶ H.alg) (s : S.pt R) (x : G.pt s) : H.pt s :=
  H.run f (G.rawEquiv _ x)

lemma act_val (f : G.alg ⟶ H.alg) (x : G.pt s) :
    (act G H f s x).val = f.hom.pt x.val := rfl

@[simp] lemma act_map (f : G.alg ⟶ H.alg)
    (φ : R →+* R') (h : s.map φ = s') (x : G.pt s) :
    act G H f s' (G.map φ h x) = H.map φ h (act G H f s x) :=
  pt.ext (Scheme.pt.pt_map ..)

@[simp] lemma act_id (x : G.pt s) : act G G (𝟙 _) _ x = x := by simp [act]

@[simp] lemma act_comp (f : G.alg ⟶ H.alg) (g : H.alg ⟶ K.alg) (x : G.pt s) :
    act G K (f ≫ g) _ x = act H K g _ (act G H f _ x) := by simp [act, raw_run]

@[simp] lemma act_alg (f : G ⟶ H) (x : G.pt s) :
    act G H f.alg _ x = f.pt s x := by simp [act]

lemma act_ext_local (G H : AGp S) {f g : G.alg ⟶ H.alg}
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) (x : G.pt s),
      act G H f s x = act G H g s x) : f = g := by
  apply H.run_ext_local
  intro R _ _ s x
  obtain ⟨x, rfl⟩ := (G.rawEquiv s).surjective x
  exact h s x

lemma act_ext (G H : AGp S) {f g : G.alg ⟶ H.alg}
    (h : ∀ {R : Type} [CommRing R] (s : S.pt R) (x : G.pt s),
      act G H f s x = act G H g s x) : f = g :=
  act_ext_local G H (fun s x => h s x)

def IsAdditive (G H : AGp S) (f : G.alg ⟶ H.alg) : Prop :=
  ∀ {R : Type} [CommRing R] (s : S.pt R) (x y : G.pt s),
    act G H f s (x + y) = act G H f s x + act G H f s y

lemma alg_isAdditive (f : G ⟶ H) : IsAdditive G H f.alg := by
  intro R _ s x y
  simp

/-- Construct a homomorphism from an additive morphism of schemes. -/
def ofAlg (G H : AGp S) (f : G.alg ⟶ H.alg) (hf : IsAdditive G H f) : G ⟶ H where
  pt s := .mk' (act G H f s) (hf s)
  naturality := act_map f

@[simp] lemma ofAlg_pt (f : G.alg ⟶ H.alg) (hf : IsAdditive G H f) (x : G.pt s) :
    (ofAlg G H f @hf).pt s x = act G H f _ x := rfl

@[simp] lemma ofAlg_alg (f : G.alg ⟶ H.alg) (hf : IsAdditive G H f) :
    (ofAlg G H f @hf).alg = f := by
  apply act_ext G H
  intros; simp

@[simp] lemma ofAlg_alg_self (f : G ⟶ H) :
    ofAlg G H f.alg (alg_isAdditive f) = f :=
  alg_injective (ofAlg_alg f.alg (alg_isAdditive f))

/-! ### Group operations -/

def zeroHom (G : AGp S) : SFT.base S ⟶ G.alg :=
  G.ofPt (fun _ => 0) (by intros; simp)

@[simp] lemma run_zeroHom (x : (SFT.base S).pt s) : G.run G.zeroHom x = 0 := by
  simp [zeroHom]

@[simp] lemma zeroHom_pt (x : (SFT.base S).pt s) :
    G.zeroHom.pt x = G.rawEquiv s 0 := by rw [← raw_run, run_zeroHom]

@[simp] lemma zeroHom_val (s : S.pt R) :
    G.zeroHom.hom.pt s = (0 : G.pt s).val :=
  congrArg Subtype.val (zeroHom_pt (SFT.basePt s))

def addHom (G : AGp S) : G.alg.prod G.alg ⟶ G.alg :=
  G.ofPt (fun x => G.run (SFT.fst _ _) x + G.run (SFT.snd _ _) x) (by intros; simp)

lemma run_addHom (x : (G.alg.prod G.alg).pt s) :
    G.run G.addHom x = G.run (SFT.fst _ _) x + G.run (SFT.snd _ _) x := by
  simp [addHom]

@[simp] lemma run_addHom_pair (x y : G.alg.pt s) :
    G.run G.addHom (SFT.pairPt x y) =
      (G.rawEquiv _).symm x + (G.rawEquiv _).symm y := by
  rw [run_addHom]; simp [run]

@[simp] lemma addHom_pair (x y : G.alg.pt s) :
    G.addHom.pt (SFT.pairPt x y) =
      G.rawEquiv _ ((G.rawEquiv _).symm x + (G.rawEquiv _).symm y) := by
  rw [← raw_run, run_addHom_pair]

def negHom (G : AGp S) : G.alg ⟶ G.alg := (-𝟙 G).alg

@[simp] lemma run_negHom (x : G.alg.pt s) :
    G.run G.negHom x = -(G.rawEquiv _).symm x := by
  simp [negHom]

@[simp] lemma negHom_pt (x : G.alg.pt s) :
    G.negHom.pt x = G.rawEquiv _ (-(G.rawEquiv _).symm x) := by
  rw [← raw_run, run_negHom]

@[simp] lemma act_negHom (x : G.pt s) :
    act G G G.negHom _ x = -x := by simp [act]

lemma symm_rawEquiv_pt (f : X ⟶ G.alg) (x : X.pt s) :
    (G.rawEquiv _).symm (f.pt x) = G.run f x := rfl

lemma pair_add (x y : G.pt s) :
    G.addHom.pt (SFT.pairPt (G.rawEquiv _ x) (G.rawEquiv _ y)) = G.rawEquiv _ (x + y) := by simp

/-- Test additivity by equality of scheme morphisms. -/
lemma isAdditive_iff (G H : AGp S) (f : G.alg ⟶ H.alg) :
    IsAdditive G H f ↔
    G.addHom ≫ f = SFT.prodMap f f ≫ H.addHom := by
  constructor
  · intro h
    apply H.run_ext
    intro R _ s z
    obtain ⟨x, hx⟩ := (G.rawEquiv s).surjective ((G.alg.fst G.alg).pt z)
    obtain ⟨y, hy⟩ := (G.rawEquiv s).surjective ((G.alg.snd G.alg).pt z)
    rw [← SFT.pairPt_fst_snd z, ← hx, ← hy]
    simpa [act, symm_rawEquiv_pt] using h s x y
  · intro h R _ s x y
    simpa only [run_comp, pair_add, SFT.prodMap_pt, SFT.fst_pairPt, SFT.snd_pairPt,
      run_addHom_pair, symm_rawEquiv_pt, act] using
      congrArg (fun g => H.run g (SFT.pairPt (G.rawEquiv _ x) (G.rawEquiv _ y))) h

@[reassoc] lemma comm_alg_addHom (f : G ⟶ H) :
    G.addHom ≫ f.alg = SFT.prodMap f.alg f.alg ≫ H.addHom :=
  (isAdditive_iff ..).mp (alg_isAdditive f)

@[reassoc (attr := simp)] lemma comm_alg_zeroHom (f : G ⟶ H) :
    G.zeroHom ≫ f.alg = H.zeroHom := by
  apply H.run_ext
  intros; simp

@[reassoc] lemma comm_alg_negHom (f : G ⟶ H) :
    G.negHom ≫ f.alg = f.alg ≫ H.negHom := by
  apply H.run_ext
  intros; simp

lemma zero_alg : (0 : G ⟶ H).alg = G.alg.toBase ≫ H.zeroHom := by
  apply H.run_ext
  intros; simp

lemma add_alg (f g : G ⟶ H) :
    (f + g).alg = SFT.pair f.alg g.alg ≫ H.addHom := by
  apply H.run_ext
  intros; simp

lemma neg_alg (f : G ⟶ H) : (-f).alg = f.alg ≫ H.negHom := by
  apply H.run_ext
  intros; simp

end OAI.NumberTheory.Transcendence.AGp
