module

public import OAI.NumberTheory.Transcendence.Lefschetz.Along
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Geo.Along.An
import OAI.NumberTheory.Transcendence.Lefschetz.SpaceCart
import OAI.NumberTheory.Transcendence.Lefschetz.AnCart

/-! # Probe compatibility with base change

For arrows along base change and compatible probes we have pullback from
one probe family to the other. For cartesian arrows this is an
isomorphism; thus stiffness can be checked on either side.
Compatibility with evaluation will also give transport compatibility.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

attribute [local implicit_reducible] SFT.baseChangeFunctor SFT.anOver SpaceOver.probe SpaceOver.fiber

variable {S T U : Scheme.{0}} {X X' : SFT S} {Y Y' : SFT T} {Z : SFT U}
  {u u' : S ⟶ T} {v : T ⟶ U}
  {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {e : C(P, S.pt ℂ)} {d : C(P, T.pt ℂ)} {c : C(P, U.pt ℂ)}

namespace AlgebraicGeometry.SFT

lemma probeArrow_mem (h : ∀ p, u.pt (e p) = d p)
    (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u)
    (x : (anProbe e).obj X) : Y.π.pt (f.pt x.val.1) = d x.val.2 := by
  have hx : X.π.pt x.val.1 = e x.val.2 := x.property
  rw [← Scheme.pt.pt_comp, hf, Scheme.pt.pt_comp, hx, h]

variable (u) in
/-- Arrow between the spaces on probes. -/
def probeArrow (h : ∀ p, u.pt (e p) = d p)
    (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) :
    (anProbe e).obj X ⟶ (anProbe d).obj Y :=
  TopCat.ofHom ⟨fun x ↦ ⟨(f.pt x.val.1, x.val.2), probeArrow_mem h f hf x⟩,
    ((f.continuous_pt.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩

lemma probeArrow_val (h : ∀ p, u.pt (e p) = d p)
    (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) (x : (anProbe e).obj X) :
    (probeArrow u h f hf x).val = (f.pt x.val.1, x.val.2) := rfl

lemma probeArrow_comp
    (h : ∀ p, u.pt (e p) = d p) (k : ∀ p, v.pt (d p) = c p)
    (w : S ⟶ U) (l : ∀ p, w.pt (e p) = c p)
    (f : X.X ⟶ Y.X) (g : Y.X ⟶ Z.X) (j : X.X ⟶ Z.X)
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Z.π = Y.π ≫ v)
    (hj : j ≫ Z.π = X.π ≫ w)
    (eq : f ≫ g = j) :
    probeArrow u h f hf ≫ probeArrow v k g hg = probeArrow w l j hj := by
  subst j
  exact ConcreteCategory.hom_ext _ _ (fun _ ↦
    Subtype.ext (Prod.ext (Scheme.pt.pt_comp ..).symm rfl))

lemma probeArrow_naturality (h : ∀ p, u.pt (e p) = d p)
    (a : X ⟶ X') (b : Y ⟶ Y')
    (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X)
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
    (eq : a.hom ≫ g = f ≫ b.hom) :
    (anProbe e).map a ≫ probeArrow u h g hg =
      probeArrow u h f hf ≫ (anProbe d).map b := by
  apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; apply Prod.ext
  swap; · rfl
  change g.pt (a.hom.pt _) = b.hom.pt (f.pt _)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, eq]

variable (u) in
def probeBC (h : ∀ p, u.pt (e p) = d p) :
    baseChangeFunctor u ⋙ anProbe e ⟶ anProbe d where
  app Y := probeArrow u h (Y.cart u).hom (Y.cart u).over
  naturality _ _ b := probeArrow_naturality h (b.baseChange u) b _ _ _ _ (by simp)

lemma probeBC_app_val (h : ∀ p, u.pt (e p) = d p)
    (x : (anProbe e).obj (Y.baseChange u)) :
    ((probeBC u h).app Y x).val = ((Y.cart u).hom.pt x.val.1, x.val.2) := rfl

lemma isIso_probeArrow (h : ∀ p, u.pt (e p) = d p)
    (f : X.X ⟶ Y.X) (hf : IsPullback f X.π Y.π u) :
    IsIso (probeArrow u h f hf.w) := by
  have sq := (((anOver S).obj X).topCart_probeFst e).paste_horiz hf.topCart_pt
  rw [show u.pt ∘ e = ⇑d from funext h] at sq
  exact (TopCat.isIso_iff_isHomeomorph _).mpr
    (((((anOver T).obj Y).topCart_probeFst d).precomp_iff _).mp sq)

instance (h : ∀ p, u.pt (e p) = d p) : IsIso (probeBC u h) := by
  have (Y : SFT T) : IsIso ((probeBC u h).app Y) := isIso_probeArrow h _ (Y.cart u).pb
  exact NatIso.isIso_of_isIso_app _

lemma probeBC_arrow (h : ∀ p, u.pt (e p) = d p)
    (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) :
    (anProbe e).map (SFT.liftBC u f hf) ≫ (probeBC u h).app Y =
      probeArrow u h f hf := by
  apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; apply Prod.ext
  · change (Y.cart u).hom.pt ((SFT.liftBC u f hf).hom.pt _) = f.pt _
    rw [← Scheme.pt.pt_comp]; simp
  · rfl

lemma probeBC_comp (h : ∀ p, u.pt (e p) = d p) (k : ∀ p, v.pt (d p) = c p)
    (w : S ⟶ U) (m : u ≫ v = w) (l : ∀ p, w.pt (e p) = c p) (Z : SFT U) :
    (probeBC u h).app (Z.baseChange v) ≫ (probeBC v k).app Z =
      (anProbe e).map (Z.baseChangeCompIso u v w m).hom ≫ (probeBC w l).app Z := by
  apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; apply Prod.ext
  · change (Z.cart v).hom.pt (((Z.baseChange v).cart u).hom.pt _) =
      (Z.cart w).hom.pt ((Z.baseChangeCompIso u v w m).hom.hom.pt _)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp]; simp
  · rfl

lemma probeBC_id (h : ∀ p, Scheme.Hom.pt (𝟙 S) (e p) = e p) (X : SFT S) :
    (probeBC (𝟙 S) h).app X = (anProbe e).map X.baseChangeIdIso.hom := by
  apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; apply Prod.ext
  · change (X.cart _).hom.pt _ = X.baseChangeIdIso.hom.hom.pt _
    simp
  · rfl

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell.Along

open SFT (probeBC anOver anProbe)

variable {A A' : Cell (SFT S)} {B B' : Cell (SFT T)} {C : Cell (SFT U)}

def probePull (f : Along A B u) (R : Type) [Ring R] (i : ℤ)
    (h : ∀ p, u.pt (e p) = d p) : B.probeB d R i →ₗ[R] A.probeB e R i :=
  f.pullS R i (probeBC u h)

variable (R : Type) [Ring R] (i : ℤ) (h : ∀ p, u.pt (e p) = d p)

lemma probePull_def (f : Along A B u) :
    f.probePull R i h = f.pullS R i (probeBC u h) := rfl

lemma probePull_comp' (f : Along A B u) (g : Along B C v)
    (k : ∀ p, v.pt (d p) = c p) (w : S ⟶ U) (m : u ≫ v = w)
    (l : ∀ p, w.pt (e p) = c p) (x) :
    (f.comp' g w m).probePull R i l x =
      f.probePull R i h (g.probePull R i k x) :=
  pullS_comp' R i _ f g w m _ _ (SFT.probeBC_comp h k w m l) x

lemma Comm.probePull {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (w : f.Comm g a b) (x) :
    Cell.pullS _ R i a (g.probePull R i h x) =
      f.probePull R i h (Cell.pullS _ R i b x) :=
  w.pullS R i (probeBC u h) x

lemma probePull_vert (a : A ⟶ A') (hid : ∀ p, Scheme.Hom.pt (𝟙 S) (e p) = e p) :
    (vert a).probePull R i hid = Cell.pullS (anProbe e) R i a :=
  pullS_vert R i a _ (SFT.probeBC_id hid)

lemma probePull_id (A : Cell (SFT S)) (hid : ∀ p, Scheme.Hom.pt (𝟙 S) (e p) = e p) :
    (id A).probePull R i hid = LinearMap.id :=
  pullS_id R i A _ (SFT.probeBC_id hid)

lemma probePull_cast (f : Along A B u) (eq : u = u')
    (h' : ∀ p, u'.pt (e p) = d p) :
    (f.cast eq).probePull R i h' = f.probePull R i h := by
  cases eq; rw [cast_rfl]

lemma IsCart.bijective_probePull {f : Along A B u} (hf : f.IsCart) :
    Function.Bijective (f.probePull R i h) :=
  hf.bijective_pullS R i _

variable {R} in
lemma postS_probePull (f : Along A B u) {R' : Type} [Ring R'] (a : R →+ R') (x) :
    A.postS _ i a (f.probePull R i h x) = f.probePull R' i h (B.postS _ i a x) :=
  postS_pullS i _ f a x

lemma resB_probePull (f : Along A B u) (j : C(Q, P))
    {e' : C(Q, S.pt ℂ)} {d' : C(Q, T.pt ℂ)}
    (he : ∀ q, e (j q) = e' q) (hd : ∀ q, d (j q) = d' q)
    (h' : ∀ q, u.pt (e' q) = d' q)
    (x) :
    A.resB R i e' e j he (f.probePull R i h x) =
      f.probePull R i h' (B.resB R i d' d j hd x) := by
  unfold resB probePull
  apply natS_pullS
  intro; rfl

lemma evB_probePull_eq_pullS (f : Along A B u) (p : P)
    {s : S.pt ℂ} {t : T.pt ℂ}
    (he : e p = s) (hd : d p = t) (hu : u.pt s = t)
    (x) :
    A.evB R i e p he (f.probePull R i h x) =
      f.pullS R i (SFT.anBC u hu) (B.evB R i d p hd x) := by
  subst s t
  unfold evB evS probePull
  apply natS_pullS
  intro Y
  apply ConcreteCategory.hom_ext
  intro y; rfl

lemma IsCart.bijective_evB_iff {f : Along A B u} (hf : f.IsCart) (h : ∀ p, u.pt (e p) = d p)
    (p : P) {s : S.pt ℂ} {t : T.pt ℂ} (he : e p = s) (hd : d p = t) :
    Function.Bijective (A.evB R i e p he) ↔ Function.Bijective (B.evB R i d p hd) := by
  subst s t
  rw [← (hf.bijective_probePull R i h).of_comp_iff,
    ← (hf.bijective_pullS R i (SFT.anBC u (h p))).of_comp_iff'
      (B.evB R i d p rfl)]
  exact iff_of_eq (congrArg Function.Bijective
    (funext (f.evB_probePull_eq_pullS R i h p rfl rfl (h p))))

lemma IsCart.stiff_iff {f : Along A B u} (hf : f.IsCart) (h : ∀ p, u.pt (e p) = d p) :
    A.Stiff (anOver S) e ↔ B.Stiff (anOver T) d := by
  constructor <;> intro g <;> constructor <;> intro L _ j X _ _ _ k x hk _ hx
  · exact (hf.bijective_evB_iff L j (e := e.comp k) (d := d.comp k)
      (fun _ ↦ h _) x rfl hx).mp (g.bijective L j k x hk rfl)
  · exact (hf.bijective_evB_iff L j (e := e.comp k) (d := d.comp k)
      (fun _ ↦ h _) x hx rfl).mpr (g.bijective L j k x hk rfl)

lemma singleS_probePull (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) (x) :
    singleS _ R i X ((single u f hf).probePull R i h x) =
      pullH R (SFT.probeArrow u h f hf).hom i (singleS _ R i Y x) :=
  singleS_pullS R i _ f hf _ (SFT.probeBC_arrow h f hf) x

lemma pairS_probePull (a : X ⟶ X') (b : Y ⟶ Y')
    (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X)
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
    (w : a.hom ≫ g = f ≫ b.hom) (x) :
    pairS _ R i a ((pair u a b f g hf hg w).probePull R i h x) =
      relPullH R _ _ (SFT.probeArrow u h g hg).hom (SFT.probeArrow u h f hf).hom
        (congrArg TopCat.Hom.hom (SFT.probeArrow_naturality h a b f g hf hg w))
        i (pairS _ R i b x) :=
  pairS_pullS R i _ a b f g hf hg w _ _ (SFT.probeBC_arrow h f hf)
    (SFT.probeBC_arrow h g hg) _ x

end OAI.NumberTheory.Transcendence.Cell.Along
