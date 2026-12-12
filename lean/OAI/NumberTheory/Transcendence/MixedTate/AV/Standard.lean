module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Coords

/-!
# Standard additive and multiplicative groups

* `GaGroup`, `GmGroup` as `AGp`. `gaPt`, `gmPt`, `gaLie`, `gmLie`,
  `gaCoords`, `gmCoords`, `gaCart`, `gmCart`.
* Vector and torus models exist with any number of coordinates.
* Projections to line groups and inclusions. See
  `VectorCoords.proj`, `.single`, `.lift`, and similarly `TorusCoords`.

Built on top of `AlgebraicGeometry.A1` and `AlgebraicGeometry.Gm`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable (k : Type) [CommRing k]

def gaPresentation : Presentation (A1 k) where
  fiber {R} _ _ := R
  grp _ := inferInstance
  coord := A1.ptEquiv
  act φ _ := φ.toAddMonoidHom
  naturality φ e x := by subst_vars; exact A1.ptEquiv_map x φ

def gmPresentation : Presentation (Gm k) where
  fiber {R} _ _ := Additive Rˣ
  grp _ := inferInstance
  coord s := (Gm.ptEquiv s).trans Additive.ofMul
  act φ _ := (Units.map φ.toMonoidHom).toAdditive
  naturality φ e x := by subst_vars; exact congrArg Additive.ofMul (Gm.ptEquiv_map x φ)

/-- The additive group. -/
@[implicit_reducible] def GaGroup : AGp (Sp k) where
  __ := (gaPresentation k).obj
  alg := A1 k

lemma GaGroup_alg : (GaGroup k).alg = A1 k := rfl

/-- The multiplicative group. -/
@[implicit_reducible] def GmGroup : AGp (Sp k) where
  __ := (gmPresentation k).obj
  alg := Gm k

lemma GmGroup_alg : (GmGroup k).alg = Gm k := rfl

variable {k} {K R R' : Type} [CommRing K] [CommRing R] [CommRing R']
variable {s : (Sp k).pt R} {s' : (Sp k).pt R'} {t : (Sp K).pt R}

def gaPt (s : (Sp k).pt R) : (GaGroup k).pt s ≃+ R := (gaPresentation k).equiv s

def gaCoords (k : Type) [CommRing k] : (GaGroup k).VectorCoords Unit where
  pt s := (gaPt s).trans (AddEquiv.funUnique _ _).symm
  naturality φ e x _ := (gaPresentation k).equiv_map φ e x

lemma gaCoords_pt (x : (GaGroup k).pt s) (i : Unit) :
    (gaCoords k).pt s x i = gaPt s x := rfl

lemma gaCoords_val (x : (GaGroup k).pt s) (i : Unit) :
    (gaCoords k).val x i = (gaPt s x) := rfl

def gmPt (s : (Sp k).pt R) : (GmGroup k).pt s ≃+ Additive Rˣ := (gmPresentation k).equiv s

def gmCoords (k : Type) [CommRing k] : (GmGroup k).TorusCoords Unit where
  pt s := (gmPt s).trans (AddEquiv.funUnique _ _).symm
  naturality φ e x _ := (gmPresentation k).equiv_map φ e x

lemma gmCoords_pt (x : (GmGroup k).pt s) (i : Unit) :
    (gmCoords k).pt s x i = gmPt s x := rfl

lemma gmCoords_val (x : (GmGroup k).pt s) (i : Unit) :
    (gmCoords k).val x i = (gmPt s x).toMul := rfl

lemma isVector_ga (k : Type) [CommRing k] : (GaGroup k).IsVector := (gaCoords k).isVector

@[simp] lemma gaPt_map (φ : R →+* R') (e : s.map φ = s') (x : (GaGroup k).pt s) :
    gaPt s' ((GaGroup k).map φ e x) = φ (gaPt s x) :=
  (gaPresentation k).equiv_map φ e x

@[simp] lemma gaPt_ratMap (s : (Sp k).pt R) (x : (GaGroup k).ratPt) :
    gaPt s ((GaGroup k).ratMap s x) = s.toRingHom (gaPt _ x) :=
  gaPt_map _ _ _

lemma gaPt_raw (x : (GaGroup k).pt s) :
    A1.ptEquiv s ((GaGroup k).rawEquiv s x) = gaPt s x := rfl

lemma isTorus_gm (k : Type) [CommRing k] : (GmGroup k).IsTorus := (gmCoords k).isTorus

@[simp] lemma gmPt_map (φ : R →+* R') (e : s.map φ = s') (x : (GmGroup k).pt s) :
    gmPt s' ((GmGroup k).map φ e x) =
      Additive.ofMul (Units.map φ.toMonoidHom (gmPt s x).toMul) :=
  (gmPresentation k).equiv_map φ e x

@[simp] lemma gmPt_ratMap (s : (Sp k).pt R) (x : (GmGroup k).ratPt) :
    gmPt s ((GmGroup k).ratMap s x) =
      Additive.ofMul (Units.map s.toRingHom.toMonoidHom (gmPt _ x).toMul) :=
  gmPt_map _ _ _

lemma gmPt_raw (x : (GmGroup k).pt s) :
    Gm.ptEquiv s ((GmGroup k).rawEquiv s x) = (gmPt s x).toMul := rfl

variable (u : Sp k ⟶ Sp K)

lemma gaPt_cartRaw (e : u.pt s = t) (x : (GaGroup k).pt s) :
    gaPt t (cartRaw (GaGroup k) (GaGroup K) (A1.cart u) e x) = gaPt s x := by
  subst t
  exact A1.ptEquiv_cart_pt u x

def gaCart : Cart u (GaGroup k) (GaGroup K) where
  alg := A1.cart u
  additive := by
    intro R _ s t e x y
    apply (gaPt t).injective
    simp [gaPt_cartRaw]

@[simp] lemma gaPt_cart (e : u.pt s = t) (x : (GaGroup k).pt s) :
    gaPt t ((gaCart u).pt e x) = gaPt s x := gaPt_cartRaw _ _ _

lemma gaCart_alg : (gaCart u).alg = A1.cart u := rfl

lemma gmPt_cartRaw (e : u.pt s = t) (x : (GmGroup k).pt s) :
    gmPt t (cartRaw (GmGroup k) (GmGroup K) (Gm.cart u) e x) = gmPt s x := by
  subst t
  exact congrArg Additive.ofMul (Gm.ptEquiv_cart_pt u x)

def gmCart : Cart u (GmGroup k) (GmGroup K) where
  alg := Gm.cart u
  additive := by
    intro R _ s t e x y
    apply (gmPt t).injective
    simp [gmPt_cartRaw]

@[simp] lemma gmPt_cart (e : u.pt s = t) (x : (GmGroup k).pt s) :
    gmPt t ((gmCart u).pt e x) = gmPt s x := gmPt_cartRaw _ _ _

lemma gmCart_alg : (gmCart u).alg = Gm.cart u := rfl

section Lie

variable [IsLocalRing R] [IsLocalRing R']

def gaLie (s : (Sp k).pt R) : (GaGroup k).Lie s ≃ₗ[R] R :=
  ((gaCoords k).lie s).trans (LinearEquiv.funUnique ..)

lemma gaCoords_lie (v : (GaGroup k).Lie s) (i : Unit) :
    (gaCoords k).lie s v i = gaLie s v := rfl

@[simp] lemma gaPt_dualPt (v : (GaGroup k).Lie s) :
    gaPt _ v.dualPt = ⟨0, gaLie s v⟩ :=
  (gaCoords k).val_dualPt v ()

@[simp] lemma gaLie_lieMap (φ : R →+* R') (e : s.map φ = s') (v : (GaGroup k).Lie s) :
    gaLie s' ((GaGroup k).lieMap φ e v) = φ (gaLie s v) :=
  (gaCoords k).lie_lieMap φ e v ()

@[simp] lemma gaLie_extend {F : Type} [Field F] (q : (Sp F).pt R) (v : (GaGroup F).ratLie) :
    gaLie q ((GaGroup F).extend q v) = q.toRingHom (gaLie _ v) :=
  gaLie_lieMap _ _ _

@[simp] lemma gaLie_cart (e : u.pt s = t) (v : (GaGroup k).Lie s) :
    gaLie t ((gaCart u).d e v) = gaLie s v :=
  (gaCoords K).lie_eq_of_val_eq (gaCoords k) _ _ () () (by
    rw [gaCoords_val, gaCoords_val, Cart.dualPt_d, gaPt_cart])

@[simp] lemma dim_GaGroup (F : Type) [Field F] : (GaGroup F).dim = 1 := (gaCoords F).dim

def gmLie (s : (Sp k).pt R) : (GmGroup k).Lie s ≃ₗ[R] R :=
  ((gmCoords k).lie s).trans (LinearEquiv.funUnique ..)

lemma gmCoords_lie (v : (GmGroup k).Lie s) (i : Unit) :
    (gmCoords k).lie s v i = gmLie s v := rfl

@[simp] lemma gmPt_dualPt (v : (GmGroup k).Lie s) :
    ((gmPt _ v.dualPt).toMul : DualNumber R) = ⟨1, gmLie s v⟩ :=
  (gmCoords k).val_dualPt v ()

@[simp] lemma gmLie_lieMap (φ : R →+* R') (e : s.map φ = s') (v : (GmGroup k).Lie s) :
    gmLie s' ((GmGroup k).lieMap φ e v) = φ (gmLie s v) :=
  (gmCoords k).lie_lieMap φ e v ()

@[simp] lemma gmLie_extend {F : Type} [Field F] (q : (Sp F).pt R) (v : (GmGroup F).ratLie) :
    gmLie q ((GmGroup F).extend q v) = q.toRingHom (gmLie _ v) :=
  gmLie_lieMap _ _ _

@[simp] lemma gmLie_cart (e : u.pt s = t) (v : (GmGroup k).Lie s) :
    gmLie t ((gmCart u).d e v) = gmLie s v :=
  (gmCoords K).lie_eq_of_val_eq (gmCoords k) _ _ () () (by
    rw [gmCoords_val, gmCoords_val, Cart.dualPt_d, gmPt_cart])

@[simp] lemma dim_GmGroup (F : Type) [Field F] : (GmGroup F).dim = 1 := (gmCoords F).dim

end Lie

section StandardGroups

variable (S : Scheme.{0})

lemma exists_VectorCoords_with (P : AGp S → Prop)
    (h₀ : P (trivialGp S)) {L : AGp S} (line : L.VectorCoords Unit)
    (hp : ∀ G : AGp S, P G → P (G.prod L))
    (ι : Type) [Finite ι] : ∃ G : AGp S, Nonempty (G.VectorCoords ι) ∧ P G := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e h => obtain ⟨G,⟨c⟩,h⟩ := h; exact ⟨G, ⟨c.reindex e⟩, h⟩
  | h_empty => exact ⟨_, ⟨(VectorCoords.trivial S).reindex (.equivOfIsEmpty ..)⟩, h₀⟩
  | h_option h =>
    obtain ⟨G,⟨c⟩,h⟩ := h
    exact ⟨_, ⟨(c.prod line).reindex (Equiv.optionEquivSumPUnit _).symm⟩, hp G h⟩

lemma exists_VectorCoords (ι : Type) [Finite ι] : ∃ G : AGp S, Nonempty (G.VectorCoords ι) := by
  let line := (gaCoords Γ(S, ⊤)).back ((GaGroup _).cart S.toSpecΓ)
  simpa only [and_true] using exists_VectorCoords_with S (fun _ => True)
    trivial line (fun _ _ => trivial) ι

lemma exists_TorusCoords_with (P : AGp S → Prop)
    (h₀ : P (trivialGp S)) {L : AGp S} (line : L.TorusCoords Unit)
    (hp : ∀ G : AGp S, P G → P (G.prod L))
    (ι : Type) [Finite ι] : ∃ G : AGp S, Nonempty (G.TorusCoords ι) ∧ P G := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e h => obtain ⟨G,⟨c⟩,h⟩ := h; exact ⟨G, ⟨c.reindex e⟩, h⟩
  | h_empty => exact ⟨_, ⟨(TorusCoords.trivial S).reindex (.equivOfIsEmpty ..)⟩, h₀⟩
  | h_option h =>
    obtain ⟨G,⟨c⟩,h⟩ := h
    exact ⟨_, ⟨(c.prod line).reindex (Equiv.optionEquivSumPUnit _).symm⟩, hp G h⟩

lemma exists_TorusCoords (ι : Type) [Finite ι] : ∃ G : AGp S, Nonempty (G.TorusCoords ι) := by
  let line := (gmCoords Γ(S, ⊤)).back ((GmGroup _).cart S.toSpecΓ)
  simpa only [and_true] using exists_TorusCoords_with S (fun _ => True)
    trivial line (fun _ _ => trivial) ι

def stdVector (ι : Type) [Finite ι] : AGp S := (exists_VectorCoords S ι).choose

def stdVectorCoords (ι : Type) [Finite ι] : (stdVector S ι).VectorCoords ι :=
  (exists_VectorCoords S ι).choose_spec.some

lemma isVector_std (ι : Type) [Finite ι] : (stdVector S ι).IsVector :=
  (stdVectorCoords S ι).isVector

def stdTorus (ι : Type) [Finite ι] : AGp S := (exists_TorusCoords S ι).choose

def stdTorusCoords (ι : Type) [Finite ι] : (stdTorus S ι).TorusCoords ι :=
  (exists_TorusCoords S ι).choose_spec.some

lemma isTorus_std (ι : Type) [Finite ι] : (stdTorus S ι).IsTorus :=
  (stdTorusCoords S ι).isTorus

end StandardGroups

variable {G H : AGp (Sp k)} {ι : Type}

namespace VectorCoords

variable (c : G.VectorCoords ι)

/-- Coordinate projection. -/
def proj (i : ι) : G ⟶ GaGroup k where
  pt s := (gaPt s).symm.toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom _ i).comp (c.pt s).toAddMonoidHom)
  naturality {R R' _ _ s s'} φ e x := by
    apply (gaPt s').injective
    simpa using c.naturality φ e x i

@[simp] lemma gaPt_proj (x : G.pt s) (i : ι) :
    gaPt s ((c.proj i).pt s x) = c.pt s x i :=
  (gaPt s).apply_symm_apply _

@[simp] lemma gaLie_proj [IsLocalRing R] (v : G.Lie s) (i : ι) :
    gaLie s ((c.proj i).d s v) = c.lie s v i :=
  (gaCoords k).lie_eq_of_val_eq c _ _ () i (by rw [gaCoords_val, dualPt_d, gaPt_proj]; rfl)

/-- A homomorphism into each coordinate. -/
def lift (f : ι → (H ⟶ GaGroup k)) : H ⟶ G where
  pt s := (c.pt s).symm.toAddMonoidHom.comp (.pi fun i =>
    (gaPt s).toAddMonoidHom.comp ((f i).pt s))
  naturality φ e x := by
    apply c.ext_pt
    intro i
    rw [val_map]
    simp [val]

@[simp] lemma pt_lift (f : ι → (H ⟶ GaGroup k)) (x : H.pt s) (i : ι) :
    c.pt s ((c.lift f).pt s x) i = gaPt s ((f i).pt s x) :=
  congrFun ((c.pt s).apply_symm_apply _) i

@[reassoc (attr := simp)] lemma lift_proj (f : ι → (H ⟶ GaGroup k)) (i : ι) :
    c.lift f ≫ c.proj i = f i := Hom.ext fun s _ => (gaPt s).injective (by simp)

include c in
lemma hom_ext {f g : H ⟶ G} (h : ∀ i, f ≫ c.proj i = g ≫ c.proj i) :
    f = g :=
  Hom.ext fun s x => (c.pt s).injective <| funext fun i => by
    simpa using congrArg (gaPt s) (congr_pt (h i) x)

@[simp] lemma lie_lift [IsLocalRing R] (f : ι → (H ⟶ GaGroup k)) (v : H.Lie s) (i : ι) :
    c.lie s ((c.lift f).d s v) i = gaLie s ((f i).d s v) := by
  rw [← gaLie_proj, ← LinearMap.comp_apply, ← d_comp, lift_proj]

/-- Coordinate inclusion. -/
def single (i : ι) : GaGroup k ⟶ G := by
  classical exact c.lift fun j => if j = i then 𝟙 _ else 0

@[reassoc (attr := simp)] lemma single_proj_same (i : ι) :
    c.single i ≫ c.proj i = 𝟙 _ := by simp [single]

@[reassoc (attr := simp)] lemma single_proj_ne {i j : ι} (h : i ≠ j) :
    c.single i ≫ c.proj j = 0 := by simp [single, h.symm]

lemma sum_proj_single [Fintype ι] :
    ∑ i : ι, c.proj i ≫ c.single i = 𝟙 _ := by
  apply c.hom_ext
  intro i
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h; simp [h]

lemma hom_ext_single [Finite ι] {f g : G ⟶ H} (h : ∀ i, c.single i ≫ f = c.single i ≫ g) :
    f = g := by
  cases nonempty_fintype ι
  rw [← Category.id_comp f, ← Category.id_comp g, ← c.sum_proj_single]
  simp [Preadditive.sum_comp, h]

lemma pt_single [DecidableEq ι] (x : (GaGroup k).pt s) (i : ι) :
    c.pt s ((c.single i).pt s x) = Pi.single i (gaPt s x) := by
  ext1 j
  simp only [single, pt_lift]
  by_cases h : j = i <;> simp [h]

lemma lie_single [DecidableEq ι] [IsLocalRing R] (v : (GaGroup k).Lie s) (i : ι) :
    c.lie s ((c.single i).d s v) = Pi.single i (gaLie s v) := by
  ext1 j
  simp only [single, lie_lift]
  by_cases h : j = i <;> simp [h]

end VectorCoords

namespace TorusCoords

variable (c : G.TorusCoords ι)

/-- Coordinate projection. -/
def proj (i : ι) : G ⟶ GmGroup k where
  pt s := (gmPt s).symm.toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom _ i).comp (c.pt s).toAddMonoidHom)
  naturality {R R' _ _ s s'} φ e x := by
    apply (gmPt s').injective
    simpa using congrArg Additive.ofMul (c.naturality φ e x i)

@[simp] lemma gmPt_proj (x : G.pt s) (i : ι) :
    gmPt s ((c.proj i).pt s x) = c.pt s x i :=
  (gmPt s).apply_symm_apply _

@[simp] lemma gmLie_proj [IsLocalRing R] (v : G.Lie s) (i : ι) :
    gmLie s ((c.proj i).d s v) = c.lie s v i :=
  (gmCoords k).lie_eq_of_val_eq c _ _ () i (by rw [gmCoords_val, dualPt_d, gmPt_proj]; rfl)

/-- A homomorphism into each coordinate. -/
def lift (f : ι → (H ⟶ GmGroup k)) : H ⟶ G where
  pt s := (c.pt s).symm.toAddMonoidHom.comp (.pi fun i =>
    (gmPt s).toAddMonoidHom.comp ((f i).pt s))
  naturality φ e x := by
    apply c.ext_pt
    intro i
    rw [val_map]
    simp [val]

@[simp] lemma pt_lift (f : ι → (H ⟶ GmGroup k)) (x : H.pt s) (i : ι) :
    c.pt s ((c.lift f).pt s x) i = gmPt s ((f i).pt s x) :=
  congrFun ((c.pt s).apply_symm_apply _) i

@[reassoc (attr := simp)] lemma lift_proj (f : ι → (H ⟶ GmGroup k)) (i : ι) :
    c.lift f ≫ c.proj i = f i := Hom.ext fun s _ => (gmPt s).injective (by simp)

include c in
lemma hom_ext {f g : H ⟶ G} (h : ∀ i, f ≫ c.proj i = g ≫ c.proj i) :
    f = g :=
  Hom.ext fun s x => (c.pt s).injective <| funext fun i => by
    simpa using congrArg (gmPt s) (congr_pt (h i) x)

@[simp] lemma lie_lift [IsLocalRing R] (f : ι → (H ⟶ GmGroup k)) (v : H.Lie s) (i : ι) :
    c.lie s ((c.lift f).d s v) i = gmLie s ((f i).d s v) := by
  rw [← gmLie_proj, ← LinearMap.comp_apply, ← d_comp, lift_proj]

/-- Coordinate inclusion. -/
def single (i : ι) : GmGroup k ⟶ G := by
  classical exact c.lift fun j => if j = i then 𝟙 _ else 0

@[reassoc (attr := simp)] lemma single_proj_same (i : ι) :
    c.single i ≫ c.proj i = 𝟙 _ := by simp [single]

@[reassoc (attr := simp)] lemma single_proj_ne {i j : ι} (h : i ≠ j) :
    c.single i ≫ c.proj j = 0 := by simp [single, h.symm]

lemma sum_proj_single [Fintype ι] :
    ∑ i : ι, c.proj i ≫ c.single i = 𝟙 _ := by
  apply c.hom_ext
  intro i
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h; simp [h]

lemma hom_ext_single [Finite ι] {f g : G ⟶ H} (h : ∀ i, c.single i ≫ f = c.single i ≫ g) :
    f = g := by
  cases nonempty_fintype ι
  rw [← Category.id_comp f, ← Category.id_comp g, ← c.sum_proj_single]
  simp [Preadditive.sum_comp, h]

lemma pt_single [DecidableEq ι] (x : (GmGroup k).pt s) (i : ι) :
    c.pt s ((c.single i).pt s x) = Pi.single i (gmPt s x) := by
  ext1 j
  simp only [single, pt_lift]
  by_cases h : j = i <;> simp [h]

lemma lie_single [DecidableEq ι] [IsLocalRing R] (v : (GmGroup k).Lie s) (i : ι) :
    c.lie s ((c.single i).d s v) = Pi.single i (gmLie s v) := by
  ext1 j
  simp only [single, lie_lift]
  by_cases h : j = i <;> simp [h]

end TorusCoords

end OAI.NumberTheory.Transcendence.AGp
