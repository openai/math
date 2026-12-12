module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
public import OAI.NumberTheory.Transcendence.Geo.Point.Ev

/-!
# Coordinates of vector groups and split tori
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped DualNumber

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {G H : AGp S} {G' : AGp T}
variable {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'}
variable {u : S ⟶ T} {t : T.pt R} {ι κ : Type}
variable {k : Type} [Field k] {A : AGp (Sp k)}

/-- Natural scalar functions of points come from a global regular function. -/
lemma exists_coord_raw (x : ∀ {R : Type} [CommRing R] (s : S.pt R), G.pt s → R)
    (h : ∀ {R R' : Type} [CommRing R] [CommRing R'] {s : S.pt R} {s' : S.pt R'}
      (φ : R →+* R') (e : s.map φ = s') (g : G.pt s),
      x s' (G.map φ e g) = φ (x s g)) :
    ∃ a : G.alg.X.Raw, G.alg.X.RegOn Set.univ a ∧
      ∀ {R : Type} [CommRing R] (s : S.pt R) (g : G.pt s), g.val.ev a = x s g := by
  let F {R : Type} [CommRing R] (p : G.alg.X.pt R) := x _ (G.mkPt p rfl)
  have hF {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (p : G.alg.X.pt R) :
      F (p.map φ) = φ (F p) :=
    h φ (Scheme.pt.pt_map _ _ _).symm (G.mkPt p rfl)
  obtain ⟨f, hf⟩ := Scheme.exists_hom_of_pt
    (fun {_} _ p => Sp.pt (Polynomial.eval₂RingHom (Int.castRingHom _) (F p)))
    (by
      intro R R' _ _ p φ
      rw [Sp.pt_map]
      exact congrArg Sp.pt (Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [hF])))
  refine ⟨f.spCoord Polynomial.X, fun y _ => f.regAt_spCoord _ y, ?_⟩
  intro R _ s g
  rw [Scheme.pt.ev_spCoord, hf, Sp.toRingHom_pt]
  simp
  obtain ⟨p, e⟩ := g
  subst s
  rfl

namespace VectorCoords

variable (c : G.VectorCoords ι)

include c in
lemma isVector [Finite ι] : G.IsVector := ⟨ι,inferInstance,⟨c⟩⟩

/-- Scalar coordinate (forgetting invertibility if applicable). -/
def val (g : G.pt s) (i : ι) : R := c.pt s g i

lemma val_def (g : G.pt s) (i : ι) :
    c.val g i = c.pt s g i := rfl

@[simp] lemma val_zero (i : ι) : c.val (0 : G.pt s) i = 0 := by simp [val]

@[simp] lemma val_add (g g' : G.pt s) (i : ι) :
    c.val (g+g') i = c.val g i + c.val g' i := by simp [val]

@[simp] lemma val_map (φ : R →+* R') (e : s.map φ = s') (g : G.pt s) (i : ι) :
    c.val (G.map φ e g) i = φ (c.val g i) := by
  simp [val, c.naturality]

lemma ext_pt {g g' : G.pt s} (h : ∀ i, c.val g i = c.val g' i) : g = g' :=
  (c.pt s).injective (funext h)

lemma exists_val (s : S.pt R) (v : ι → R) :
    ∃ g : G.pt s, ∀ i, c.val g i = v i :=
  ⟨(c.pt s).symm v, by simp [val]⟩

lemma exists_raw (i : ι) :
    ∃ a : G.alg.X.Raw, G.alg.X.RegOn Set.univ a ∧
      ∀ {R : Type} [CommRing R] (s : S.pt R) (g : G.pt s), g.val.ev a = c.val g i :=
  exists_coord_raw (fun _ g => c.val g i) (fun φ e g => c.val_map φ e g i)

def raw (i : ι) : G.alg.X.Raw := (c.exists_raw i).choose

lemma regAt_raw (i : ι) (y : G.alg.X) : G.alg.X.RegAt y (c.raw i) :=
  (c.exists_raw i).choose_spec.1 y trivial

lemma ev_raw (i : ι) (g : G.pt s) : g.val.ev (c.raw i) = c.val g i :=
  (c.exists_raw i).choose_spec.2 s g

lemma eval_raw [IsLocalRing R] (i : ι) (g : G.pt s) :
    g.val.eval (c.raw i) = c.val g i := by rw [← g.val.ev_eq_eval (c.regAt_raw ..), ev_raw]

section Lie
variable [IsLocalRing R]

def lin (s : S.pt R) : G.Lie s →ₗ[R] (ι → R) :=
  LinearMap.pi fun i => Lie.eval G s (c.raw i)

lemma val_dual (v : G.Lie s) (i : ι) :
    c.val v.dualPt i = ⟨0, c.lin s v i⟩ := by
  rw [← eval_raw, eval_dualPt, eval_raw, val_zero]
  rfl

/-- Lie coordinates. -/
def lie (s : S.pt R) : G.Lie s ≃ₗ[R] (ι → R) :=
  LinearEquiv.ofBijective (c.lin s) (by
    constructor
    · intro v w h
      exact dualPt_injective (c.ext_pt fun _ => by rw [val_dual, h, val_dual])
    · intro y
      obtain ⟨g,hg⟩ := c.exists_val (thick s) (fun i => ⟨0, y i⟩)
      obtain ⟨v,rfl⟩ := exists_dualPt g (c.ext_pt fun i => by
        rw [redDual, val_map, hg, val_zero]; rfl)
      exact ⟨v,funext fun i => congrArg TrivSqZeroExt.snd ((c.val_dual _ i).symm.trans (hg i))⟩)

@[simp] lemma val_dualPt (v : G.Lie s) (i : ι) :
    c.val v.dualPt i = ⟨0, c.lie s v i⟩ :=
  c.val_dual v i

lemma lie_apply (v : G.Lie s) (i : ι) : c.lie s v i = v.tan.raw (c.raw i) := rfl

end Lie

@[simp] lemma lie_lieMap [IsLocalRing R] [IsLocalRing R']
    (φ : R →+* R') (e : s.map φ = s') (v : G.Lie s) (i : ι) :
    c.lie s' (G.lieMap φ e v) i = φ (c.lie s v i) :=
  lieMap_raw_of_reg _ _ _ _ (c.regAt_raw ..)

@[simp] lemma val_ratMap (c : A.VectorCoords ι) (q : (Sp k).pt R) (g : A.ratPt) (i : ι) :
    c.val (A.ratMap q g) i = q.toRingHom (c.val g i) := c.val_map ..

@[simp] lemma lie_extend [IsLocalRing R] (c : A.VectorCoords ι)
    (q : (Sp k).pt R) (v : A.ratLie) (i : ι) :
    c.lie q (A.extend q v) i = q.toRingHom (c.lie _ v i) :=
  c.lie_lieMap ..

include c in
lemma finrank (q : S.pt k) [Fintype ι] : Module.finrank k (G.Lie q) = Fintype.card ι :=
  (c.lie q).finrank_eq.trans (by simp)

lemma dim (c : A.VectorCoords ι) [Fintype ι] : A.dim = Fintype.card ι := c.finrank _

/-- Identify groups with the same coordinate space. -/
def iso (d : H.VectorCoords ι) : G ≅ H :=
  isoMk (fun s => (c.pt s).trans (d.pt s).symm) (by
    intro R R' _ _ s s' φ e g
    apply d.ext_pt
    intro i
    rw [d.val_map, val, val]
    simp [c.naturality])

@[simp] lemma pt_iso (d : H.VectorCoords ι) (g : G.pt s) :
    d.pt s ((c.iso d).hom.pt s g) = c.pt s g := by simp [iso]

@[simp] lemma val_iso (d : H.VectorCoords ι) (g : G.pt s) (i : ι) :
    d.val ((c.iso d).hom.pt s g) i = c.val g i := by simp [val]

lemma lie_eq_of_val_eq [IsLocalRing R] (d : G'.VectorCoords κ)
    (v : G.Lie s) (w : G'.Lie t) (i : ι) (j : κ)
    (h : c.val v.dualPt i = d.val w.dualPt j) :
    c.lie s v i = d.lie t w j := by
  rw [val_dualPt, val_dualPt] at h
  exact congrArg TrivSqZeroExt.snd h

@[simp] lemma lie_iso [IsLocalRing R] (d : H.VectorCoords ι) (v : G.Lie s) :
    d.lie s ((c.iso d).hom.d s v) = c.lie s v :=
  funext fun _ => lie_eq_of_val_eq _ _ _ _ _ _ (by simp only [dualPt_d, val_iso])

/-- Pull coordinates back via a Cartesian morphism. -/
def back (c : G'.VectorCoords ι) (a : Cart u G G') : G.VectorCoords ι where
  pt s := (a.pt rfl).trans (c.pt _)
  naturality φ h g i := by
    dsimp
    rw [a.pt_map rfl rfl φ h (by rw [← h]; simp), c.naturality]

lemma back_pt (c : G'.VectorCoords ι) (a : Cart u G G') (e : u.pt s = t) (g : G.pt s) :
    (c.back a).pt s g = c.pt t (a.pt e g) := by subst t; rfl

lemma back_val (c : G'.VectorCoords ι) (a : Cart u G G') (e : u.pt s = t)
    (g : G.pt s) (i : ι) : (c.back a).val g i = c.val (a.pt e g) i := by subst t; rfl

lemma back_lie [IsLocalRing R] (c : G'.VectorCoords ι) (a : Cart u G G')
    (e : u.pt s = t) (v : G.Lie s) :
    (c.back a).lie s v = c.lie t (a.d e v) :=
  funext fun _ => lie_eq_of_val_eq _ _ _ _ _ _ (by rw [Cart.dualPt_d, back_val _ _ (thick_pt e)])

/-- Coordinates for a product. -/
def prod (d : H.VectorCoords κ) : (G.prod H).VectorCoords (ι ⊕ κ) where
  pt s := (prodPtEquiv G H s).trans <|
    ((c.pt s).prodCongr (d.pt s)).trans $
      (LinearEquiv.sumArrowLequivProdArrow ι κ ℤ _).symm.toAddEquiv
  naturality φ h g i := by
    simp only [AddEquiv.trans_apply, prodPtEquiv_apply, Hom.naturality]
    cases i with
    | inl i => exact c.naturality φ h ((fst G H).pt _ g) i
    | inr i => exact d.naturality φ h ((snd G H).pt _ g) i

@[simp] lemma prod_pt_inl (d : H.VectorCoords κ) (g : (G.prod H).pt s) (i : ι) :
    (c.prod d).pt s g (.inl i) = c.pt s ((fst G H).pt s g) i := rfl

@[simp] lemma prod_val_inl (d : H.VectorCoords κ) (g : (G.prod H).pt s) (i : ι) :
    (c.prod d).val g (.inl i) = c.val ((fst G H).pt s g) i := rfl

@[simp] lemma prod_lie_inl [IsLocalRing R] (d : H.VectorCoords κ)
    (v : (G.prod H).Lie s) (i : ι) :
    (c.prod d).lie s v (.inl i) = c.lie s ((fst G H).d s v) i :=
  lie_eq_of_val_eq _ _ _ _ _ _ (by rw [dualPt_d, prod_val_inl])

@[simp] lemma prod_pt_inr (d : H.VectorCoords κ) (g : (G.prod H).pt s) (i : κ) :
    (c.prod d).pt s g (.inr i) = d.pt s ((snd G H).pt s g) i := rfl

@[simp] lemma prod_val_inr (d : H.VectorCoords κ) (g : (G.prod H).pt s) (i : κ) :
    (c.prod d).val g (.inr i) = d.val ((snd G H).pt s g) i := rfl

@[simp] lemma prod_lie_inr [IsLocalRing R] (d : H.VectorCoords κ)
    (v : (G.prod H).Lie s) (i : κ) :
    (c.prod d).lie s v (.inr i) = d.lie s ((snd G H).d s v) i :=
  lie_eq_of_val_eq _ _ _ _ _ _ (by rw [dualPt_d, prod_val_inr])

def trivial (S : Scheme.{0}) : (trivialGp S).VectorCoords Empty where
  pt s :=
    letI : Unique ((trivialGp S).pt s) := ⟨⟨0⟩, fun _ => Subsingleton.elim ..⟩
    AddEquiv.ofUnique
  naturality _ _ _ i := i.elim

def reindex (e : ι ≃ κ) : G.VectorCoords κ where
  pt s := (c.pt s).trans
    { Equiv.arrowCongr e (Equiv.refl _) with map_add' := fun _ _ => rfl }
  naturality φ h g i := c.naturality φ h g (e.symm i)

@[simp] lemma reindex_pt (e : ι ≃ κ) (g : G.pt s) (i : κ) :
    (c.reindex e).pt s g i = c.pt s g (e.symm i) := rfl

@[simp] lemma reindex_val (e : ι ≃ κ) (g : G.pt s) (i : κ) :
    (c.reindex e).val g i = c.val g (e.symm i) := rfl

@[simp] lemma reindex_lie [IsLocalRing R] (e : ι ≃ κ) (v : G.Lie s) (i : κ) :
    (c.reindex e).lie s v i = c.lie s v (e.symm i) :=
  lie_eq_of_val_eq _ _ _ _ _ _ rfl

end VectorCoords

namespace TorusCoords

variable (c : G.TorusCoords ι)

include c in
lemma isTorus [Finite ι] : G.IsTorus := ⟨ι,inferInstance,⟨c⟩⟩

/-- Scalar coordinate (forgetting invertibility if applicable). -/
def val (g : G.pt s) (i : ι) : R := (c.pt s g i).toMul

lemma val_def (g : G.pt s) (i : ι) :
    c.val g i = (c.pt s g i).toMul := rfl

@[simp] lemma val_zero (i : ι) : c.val (0 : G.pt s) i = 1 := by simp [val]

@[simp] lemma val_add (g g' : G.pt s) (i : ι) :
    c.val (g+g') i = c.val g i * c.val g' i := by simp [val]

lemma val_unit (g : G.pt s) (i : ι) : IsUnit (c.val g i) := (c.pt s g i).toMul.isUnit

@[simp] lemma val_map (φ : R →+* R') (e : s.map φ = s') (g : G.pt s) (i : ι) :
    c.val (G.map φ e g) i = φ (c.val g i) := by
  simp [val, c.naturality]

lemma ext_pt {g g' : G.pt s} (h : ∀ i, c.val g i = c.val g' i) : g = g' :=
  (c.pt s).injective (funext fun i => Additive.ext (Units.ext (h i)))

lemma exists_val (s : S.pt R) (v : ι → R) (hv : ∀ i, IsUnit (v i)) :
    ∃ g : G.pt s, ∀ i, c.val g i = v i :=
  ⟨(c.pt s).symm (fun i => Additive.ofMul (hv i).unit), by simp [val]⟩

lemma exists_raw (i : ι) :
    ∃ a : G.alg.X.Raw, G.alg.X.RegOn Set.univ a ∧
      ∀ {R : Type} [CommRing R] (s : S.pt R) (g : G.pt s), g.val.ev a = c.val g i :=
  exists_coord_raw (fun _ g => c.val g i) (fun φ e g => c.val_map φ e g i)

def raw (i : ι) : G.alg.X.Raw := (c.exists_raw i).choose

lemma regAt_raw (i : ι) (y : G.alg.X) : G.alg.X.RegAt y (c.raw i) :=
  (c.exists_raw i).choose_spec.1 y trivial

lemma ev_raw (i : ι) (g : G.pt s) : g.val.ev (c.raw i) = c.val g i :=
  (c.exists_raw i).choose_spec.2 s g

lemma eval_raw [IsLocalRing R] (i : ι) (g : G.pt s) :
    g.val.eval (c.raw i) = c.val g i := by rw [← g.val.ev_eq_eval (c.regAt_raw ..), ev_raw]

section Lie
variable [IsLocalRing R]

def lin (s : S.pt R) : G.Lie s →ₗ[R] (ι → R) :=
  LinearMap.pi fun i => Lie.eval G s (c.raw i)

lemma val_dual (v : G.Lie s) (i : ι) :
    c.val v.dualPt i = ⟨1, c.lin s v i⟩ := by
  rw [← eval_raw, eval_dualPt, eval_raw, val_zero]
  rfl

/-- Lie coordinates. -/
def lie (s : S.pt R) : G.Lie s ≃ₗ[R] (ι → R) :=
  LinearEquiv.ofBijective (c.lin s) (by
    constructor
    · intro v w h
      exact dualPt_injective (c.ext_pt fun _ => by rw [val_dual, h, val_dual])
    · intro y
      obtain ⟨g,hg⟩ := c.exists_val (thick s) (fun i => ⟨1, y i⟩)
        (fun i => IsLocalHom.map_nonunit (f := DualNumber.red R) _ isUnit_one)
      obtain ⟨v,rfl⟩ := exists_dualPt g (c.ext_pt fun i => by
        rw [redDual, val_map, hg, val_zero]; rfl)
      exact ⟨v,funext fun i => congrArg TrivSqZeroExt.snd ((c.val_dual _ i).symm.trans (hg i))⟩)

@[simp] lemma val_dualPt (v : G.Lie s) (i : ι) :
    c.val v.dualPt i = ⟨1, c.lie s v i⟩ :=
  c.val_dual v i

lemma lie_apply (v : G.Lie s) (i : ι) : c.lie s v i = v.tan.raw (c.raw i) := rfl

end Lie

@[simp] lemma lie_lieMap [IsLocalRing R] [IsLocalRing R']
    (φ : R →+* R') (e : s.map φ = s') (v : G.Lie s) (i : ι) :
    c.lie s' (G.lieMap φ e v) i = φ (c.lie s v i) :=
  lieMap_raw_of_reg _ _ _ _ (c.regAt_raw ..)

@[simp] lemma val_ratMap (c : A.TorusCoords ι) (q : (Sp k).pt R) (g : A.ratPt) (i : ι) :
    c.val (A.ratMap q g) i = q.toRingHom (c.val g i) := c.val_map ..

@[simp] lemma lie_extend [IsLocalRing R] (c : A.TorusCoords ι)
    (q : (Sp k).pt R) (v : A.ratLie) (i : ι) :
    c.lie q (A.extend q v) i = q.toRingHom (c.lie _ v i) :=
  c.lie_lieMap ..

include c in
lemma finrank (q : S.pt k) [Fintype ι] : Module.finrank k (G.Lie q) = Fintype.card ι :=
  (c.lie q).finrank_eq.trans (by simp)

lemma dim (c : A.TorusCoords ι) [Fintype ι] : A.dim = Fintype.card ι := c.finrank _

/-- Identify groups with the same coordinate space. -/
def iso (d : H.TorusCoords ι) : G ≅ H :=
  isoMk (fun s => (c.pt s).trans (d.pt s).symm) (by
    intro R R' _ _ s s' φ e g
    apply d.ext_pt
    intro i
    rw [d.val_map, val, val]
    simp [c.naturality])

@[simp] lemma pt_iso (d : H.TorusCoords ι) (g : G.pt s) :
    d.pt s ((c.iso d).hom.pt s g) = c.pt s g := by simp [iso]

@[simp] lemma val_iso (d : H.TorusCoords ι) (g : G.pt s) (i : ι) :
    d.val ((c.iso d).hom.pt s g) i = c.val g i := by simp [val]

lemma lie_eq_of_val_eq [IsLocalRing R] (d : G'.TorusCoords κ)
    (v : G.Lie s) (w : G'.Lie t) (i : ι) (j : κ)
    (h : c.val v.dualPt i = d.val w.dualPt j) :
    c.lie s v i = d.lie t w j := by
  rw [val_dualPt, val_dualPt] at h
  exact congrArg TrivSqZeroExt.snd h

@[simp] lemma lie_iso [IsLocalRing R] (d : H.TorusCoords ι) (v : G.Lie s) :
    d.lie s ((c.iso d).hom.d s v) = c.lie s v :=
  funext fun _ => lie_eq_of_val_eq _ _ _ _ _ _ (by simp only [dualPt_d, val_iso])

/-- Pull coordinates back via a Cartesian morphism. -/
def back (c : G'.TorusCoords ι) (a : Cart u G G') : G.TorusCoords ι where
  pt s := (a.pt rfl).trans (c.pt _)
  naturality φ h g i := by
    dsimp
    rw [a.pt_map rfl rfl φ h (by rw [← h]; simp), c.naturality]
    rfl

lemma back_pt (c : G'.TorusCoords ι) (a : Cart u G G') (e : u.pt s = t) (g : G.pt s) :
    (c.back a).pt s g = c.pt t (a.pt e g) := by subst t; rfl

lemma back_val (c : G'.TorusCoords ι) (a : Cart u G G') (e : u.pt s = t)
    (g : G.pt s) (i : ι) : (c.back a).val g i = c.val (a.pt e g) i := by subst t; rfl

lemma back_lie [IsLocalRing R] (c : G'.TorusCoords ι) (a : Cart u G G')
    (e : u.pt s = t) (v : G.Lie s) :
    (c.back a).lie s v = c.lie t (a.d e v) :=
  funext fun _ => lie_eq_of_val_eq _ _ _ _ _ _ (by rw [Cart.dualPt_d, back_val _ _ (thick_pt e)])

/-- Coordinates for a product. -/
def prod (d : H.TorusCoords κ) : (G.prod H).TorusCoords (ι ⊕ κ) where
  pt s := (prodPtEquiv G H s).trans <|
    ((c.pt s).prodCongr (d.pt s)).trans $
      (LinearEquiv.sumArrowLequivProdArrow ι κ ℤ _).symm.toAddEquiv
  naturality φ h g i := by
    simp only [AddEquiv.trans_apply, prodPtEquiv_apply, Hom.naturality]
    cases i with
    | inl i => exact c.naturality φ h ((fst G H).pt _ g) i
    | inr i => exact d.naturality φ h ((snd G H).pt _ g) i

@[simp] lemma prod_pt_inl (d : H.TorusCoords κ) (g : (G.prod H).pt s) (i : ι) :
    (c.prod d).pt s g (.inl i) = c.pt s ((fst G H).pt s g) i := rfl

@[simp] lemma prod_val_inl (d : H.TorusCoords κ) (g : (G.prod H).pt s) (i : ι) :
    (c.prod d).val g (.inl i) = c.val ((fst G H).pt s g) i := rfl

@[simp] lemma prod_lie_inl [IsLocalRing R] (d : H.TorusCoords κ)
    (v : (G.prod H).Lie s) (i : ι) :
    (c.prod d).lie s v (.inl i) = c.lie s ((fst G H).d s v) i :=
  lie_eq_of_val_eq _ _ _ _ _ _ (by rw [dualPt_d, prod_val_inl])

@[simp] lemma prod_pt_inr (d : H.TorusCoords κ) (g : (G.prod H).pt s) (i : κ) :
    (c.prod d).pt s g (.inr i) = d.pt s ((snd G H).pt s g) i := rfl

@[simp] lemma prod_val_inr (d : H.TorusCoords κ) (g : (G.prod H).pt s) (i : κ) :
    (c.prod d).val g (.inr i) = d.val ((snd G H).pt s g) i := rfl

@[simp] lemma prod_lie_inr [IsLocalRing R] (d : H.TorusCoords κ)
    (v : (G.prod H).Lie s) (i : κ) :
    (c.prod d).lie s v (.inr i) = d.lie s ((snd G H).d s v) i :=
  lie_eq_of_val_eq _ _ _ _ _ _ (by rw [dualPt_d, prod_val_inr])

def trivial (S : Scheme.{0}) : (trivialGp S).TorusCoords Empty where
  pt s :=
    letI : Unique ((trivialGp S).pt s) := ⟨⟨0⟩, fun _ => Subsingleton.elim ..⟩
    AddEquiv.ofUnique
  naturality _ _ _ i := i.elim

def reindex (e : ι ≃ κ) : G.TorusCoords κ where
  pt s := (c.pt s).trans
    { Equiv.arrowCongr e (Equiv.refl _) with map_add' := fun _ _ => rfl }
  naturality φ h g i := c.naturality φ h g (e.symm i)

@[simp] lemma reindex_pt (e : ι ≃ κ) (g : G.pt s) (i : κ) :
    (c.reindex e).pt s g i = c.pt s g (e.symm i) := rfl

@[simp] lemma reindex_val (e : ι ≃ κ) (g : G.pt s) (i : κ) :
    (c.reindex e).val g i = c.val g (e.symm i) := rfl

@[simp] lemma reindex_lie [IsLocalRing R] (e : ι ≃ κ) (v : G.Lie s) (i : κ) :
    (c.reindex e).lie s v i = c.lie s v (e.symm i) :=
  lie_eq_of_val_eq _ _ _ _ _ _ rfl

end TorusCoords

lemma IsVector.of_cart (h : G'.IsVector) (a : Cart u G G') : G.IsVector := by
  obtain ⟨_,_,c⟩ := h
  exact (c.some.back a).isVector

lemma IsVector.baseChange (h : G'.IsVector) (u : S ⟶ T) : (G'.baseChange u).IsVector :=
  h.of_cart (G'.cart u)

lemma IsVector.iso (h : G.IsVector) (e : G ≅ H) : H.IsVector :=
  h.of_cart (Cart.ofIso e.symm)

lemma isVector_trivial (S : Scheme.{0}) : (trivialGp S).IsVector :=
  (VectorCoords.trivial S).isVector

lemma IsVector.prod (hG : G.IsVector) (hH : H.IsVector) : (G.prod H).IsVector := by
  obtain ⟨_,_,c⟩ := hG
  obtain ⟨_,_,d⟩ := hH
  exact (c.some.prod d.some).isVector

lemma IsTorus.of_cart (h : G'.IsTorus) (a : Cart u G G') : G.IsTorus := by
  obtain ⟨_,_,c⟩ := h
  exact (c.some.back a).isTorus

lemma IsTorus.baseChange (h : G'.IsTorus) (u : S ⟶ T) : (G'.baseChange u).IsTorus :=
  h.of_cart (G'.cart u)

lemma IsTorus.iso (h : G.IsTorus) (e : G ≅ H) : H.IsTorus :=
  h.of_cart (Cart.ofIso e.symm)

lemma isTorus_trivial (S : Scheme.{0}) : (trivialGp S).IsTorus :=
  (TorusCoords.trivial S).isTorus

lemma IsTorus.prod (hG : G.IsTorus) (hH : H.IsTorus) : (G.prod H).IsTorus := by
  obtain ⟨_,_,c⟩ := hG
  obtain ⟨_,_,d⟩ := hH
  exact (c.some.prod d.some).isTorus

lemma IsVector.exists_coords (h : A.IsVector) : Nonempty (A.VectorCoords (Fin A.dim)) := by
  obtain ⟨i,hi,⟨c⟩⟩ := h
  let := Fintype.ofFinite i
  rw [c.dim]
  exact ⟨c.reindex (Fintype.equivFin i)⟩

def IsVector.coords (h : A.IsVector) : A.VectorCoords (Fin A.dim) :=
  h.exists_coords.some

lemma IsTorus.exists_coords (h : A.IsTorus) : Nonempty (A.TorusCoords (Fin A.dim)) := by
  obtain ⟨i,hi,⟨c⟩⟩ := h
  let := Fintype.ofFinite i
  rw [c.dim]
  exact ⟨c.reindex (Fintype.equivFin i)⟩

def IsTorus.coords (h : A.IsTorus) : A.TorusCoords (Fin A.dim) :=
  h.exists_coords.some

end OAI.NumberTheory.Transcendence.AGp
