module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Root
public import OAI.NumberTheory.Langlands.AG.ZMT
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Model
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# The adjusted coordinates at the boundary

Setting the first coordinate to zero identifies the special polynomial base.
The remaining coordinates recover the cut morphism up to power changes. Since
the boundary has that cut map isolated at the site, the adjusted coordinates
in total space have isolated site, also on the root model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall

section
variable {k : Type} [Field k] {ι : Type} {A B : CommAlgCat.{0} k}

def face : P k (Option ι) ⟶ P k ι := poly (Option.elim · 0 var)
def back : P k ι ⟶ P k (Option ι) := poly (var ∘ some)

lemma face_none : (face (ι := ι) (k := k)).hom (var none) = 0 := poly_var _ _

lemma face_some (i : ι) : (face (k := k)).hom (var (some i)) = var i := poly_var _ _

lemma back_var (i : ι) : (back (k := k)).hom (var i) = var (some i) := poly_var _ _

lemma back_face : back ≫ face = 𝟙 (P k ι) :=
  poly_ext (fun i => by change face.hom (back.hom _) = var i; rw [back_var, face_some])

lemma face_back {f : P k (Option ι) ⟶ A} (h : f.hom (var none) = 0) :
    face ≫ back ≫ f = f := by
  refine poly_ext (fun i => ?_)
  change f.hom (back.hom (face.hom _)) = _
  cases i
  · rw [face_none, map_zero, map_zero, h]
  · rw [face_some, back_var]

lemma face_eq_zero (x : P k (Option ι)) : face.hom x = 0 ↔ var none ∣ x := by
  constructor
  · intro h
    let I := Ideal.span ({var none} : Set (P k (Option ι)))
    let f := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
    have eq : f.hom (var none) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change f.hom x = 0
    rw [← face_back eq]
    change f.hom (back.hom (face.hom _)) = _
    rw [h, map_zero, map_zero]
  · rintro ⟨y, rfl⟩
    rw [map_mul, face_none, zero_mul]

/-- Base rational point. -/
def here (x : A ⟶ baseAlg k) : pt k ⟶ Spec A :=
  (ptIso _).hom ≫ Spec.map x

lemma here_restrict (x : B ⟶ baseAlg k) (i : A ⟶ B) :
    here x ≫ Spec.map i = here (i ≫ x) := rfl

lemma here_zero (x : A ⟶ baseAlg k) (r : A) :
    r ∈ (ptSpec A (bpt (here x))).asIdeal ↔ x.hom r = 0 := by
  erw [bpt, basePt, ptMap_point, ptSpec_point]
  rfl

def origin : P k ι ⟶ baseAlg k := poly (fun _ => 0)

lemma origin_var (i : ι) : (origin (k := k)).hom (var i) = 0 := poly_var _ _

lemma back_origin : back (k := k) (ι := ι) ≫ origin = origin :=
  poly_ext fun i => by change origin.hom (back.hom _) = _; rw [back_var, origin_var, origin_var]

lemma face_origin : face (k := k) (ι := ι) ≫ origin = origin :=
  poly_ext fun i => by
    change origin.hom (face.hom _) = _
    cases i
    · rw [face_none, map_zero, origin_var]
    · rw [face_some, origin_var, origin_var]

end

variable {G : Ground} {σ ρ : Type} {D : Raw G σ ρ}

abbrev Raw.spot (D : Raw G σ ρ) : D.R ⟶ baseAlg G.k := CommAlgCat.ofHom D.x

namespace Root
variable (M : Root D)

def spot : M.B ⟶ baseAlg G.k := M.send ≫ D.spot
def path : P G.k (I σ ρ) ⟶ D.R := M.adjusted ≫ M.send

lemma path_s : M.path.hom (var none) ^ M.q = D.t := by
  change M.send.hom ((poly _).hom _) ^ _ = _
  rw [poly_var]
  exact M.pow_s

lemma path_u (i : σ) : M.path.hom (var (some (.inl i))) ^ M.q = D.w i := by
  change M.send.hom ((poly _).hom _) ^ _ = _
  rw [poly_var]
  exact M.power (some (.inl i))

lemma path_new (i : ρ) :
    M.path.hom (var (some (.inr i))) = D.S i + D.t * M.send.hom (M.v i) := by
  change M.send.hom ((poly _).hom _) = _
  rw [poly_var]
  change M.send.hom (_ + _ * _) = _
  rw [map_add, M.reaches, map_mul, map_pow, M.pow_s]

lemma zero_s {x : (Spec D.R).Pt} :
    x ∈ D.ts.zeroSet ↔
      M.path.hom (var none) ∈ (ptSpec _ x).asIdeal := by
  rw [← (ptSpec _ x).isPrime.pow_mem_iff_mem _ M.pos, path_s]
  exact scalar_zero ..

lemma center (h : D.Centered) : M.adjusted ≫ M.spot = origin := by
  refine poly_ext fun i => ?_
  rw [origin_var]
  change D.x (M.path.hom _) = 0
  rcases i with _ | (i|i)
  · exact (pow_eq_zero_iff M.pos.ne').mp (by rw [← map_pow, path_s, h.1])
  · exact (pow_eq_zero_iff M.pos.ne').mp (by rw [← map_pow, path_u, h.2.1])
  · rw [path_new, map_add, map_mul, h.1, zero_mul, add_zero, h.2.2.2]

def specialMap (H : Geometry D) : H.Y ⟶ Spec (P G.k (J σ ρ)) :=
  H.i ≫ Spec.map (back ≫ M.path)

lemma special_site (H : Geometry D) :
    H.y ≫ M.specialMap H = here origin := by
  rw [specialMap, ← Category.assoc, H.lift]
  change here D.spot ≫ _ = _
  rw [here_restrict, Category.assoc, show M.path ≫ D.spot = origin from M.center H.centered,
    back_origin]

variable [ChartedAPI G.k]

lemma nil_special (H : Geometry D) {A : G.Alg} (z : H.Y A) :
    (show D.R ⟶ A from H.i.app z).hom (M.path.hom (var none)) = 0 := by
  let s := M.path.hom (var none)
  refine FLocal.ring_eq (((mem_red _).mp (H.special.charted.reduced z)).mono ?_)
  rintro T φ ⟨B, _, y, _, ψ, eq⟩
  let v : D.R ⟶ B := H.i.app y
  have h : v.hom s = 0 := by
    refine IsNilpotent.eq_zero ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    have hmem := M.zero_s.mp (show ptMap H.i (point y ⟨I, hI⟩) ∈ D.ts.zeroSet by
      rw [← H.range]; exact Set.mem_range_self _)
    rw [ptMap_point, ptSpec_point] at hmem
    exact hmem
  have e : v ≫ ψ = H.i.app z ≫ φ := by
    change (Spec D.R).map _ (H.i.app _) = (Spec D.R).map _ (H.i.app _)
    rw [← Hom.naturality, ← Hom.naturality, eq]
  change ((H.i.app z) ≫ φ).hom s = φ.hom 0
  rw [← e]
  change ψ.hom (v.hom _) = _
  rw [h, map_zero, map_zero]

lemma via_face (H : Geometry D) :
    M.specialMap H ≫ Spec.map face = H.i ≫ Spec.map M.path :=
  Space.hom_ext fun _ z => face_back (f := M.path ≫ H.i.app z) (M.nil_special H z)

def pitch : J σ ρ → ℕ := Sum.elim (fun _ => M.q) (fun _ => 1)

lemma cut (H : Geometry D) :
    H.i ≫ D.cut = M.specialMap H ≫
      Spec.map (poly (fun i => var i ^ M.pitch i)) ≫ plane G.k _ := by
  refine Space.hom_ext (fun A z => Prod.ext rfl (funext fun i => ?_))
  let v : D.R ⟶ A := H.i.app z
  change v.hom (Sum.elim _ _ _) =
    v.hom (M.path.hom (back.hom ((poly _).hom (var i))))
  have e : v.hom D.t = 0 := by
    rw [← M.path_s, map_pow, show v.hom _ = 0 from M.nil_special H z, zero_pow M.pos.ne']
  rw [poly_var, map_pow, back_var, map_pow]
  cases i with
  | inl i => exact congrArg v.hom (M.path_u i).symm
  | inr i =>
    rw [show M.pitch _ = 1 from rfl, pow_one, path_new, map_add, map_mul, e, zero_mul, add_zero]
    rfl

lemma iso_special (H : Geometry D) : IsolatedAt (M.specialMap H) H.y :=
  IsolatedAt.of_comp (M.cut H ▸ H.iso)

lemma thin (H : Geometry D) :
    ThinAt (Spec.map M.adjusted) (bpt (here M.spot)) := by
  have lift : H.y ≫ H.i ≫ Spec.map M.send = here M.spot := by
    rw [← Category.assoc, H.lift]
    rfl
  rw [← lift, bpt_comp, ptMap_comp]
  refine ThinAt.image (show ThinAt (Spec.map M.path) (ptMap H.i (bpt H.y)) from ?_)
    M.rooted.perfectEquiv.isHomeomorph.isOpenMap
  obtain ⟨s, hs, mem, cond⟩ := M.iso_special H
  obtain ⟨_, ho, rfl⟩ := H.closed.pt.isInducing.isOpen_iff.mp hs
  refine ⟨_, ho, mem, fun z mz e => ?_⟩
  have mark (x) : x ∈ Set.range (ptMap H.i) ↔
      var none ∈ (ptSpec _ (ptMap (Spec.map M.path) x)).asIdeal := by
    rw [H.range, ptSpec_ptMap]; exact M.zero_s
  obtain ⟨z, rfl⟩ := (mark z).mpr (by rw [e]; exact (mark _).mp (Set.mem_range_self _))
  apply congrArg _ (cond z mz ?_)
  simp only [specialMap, Spec.map_comp, ptMap_comp]
  rw [e]

end Root

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
