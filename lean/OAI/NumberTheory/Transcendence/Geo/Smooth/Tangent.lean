module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
public import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift

/-! # Tangent vectors and dual-number points of schemes

Also change of coefficients, compatibility with fiber products,
and finite-dimensionality.
-/

@[expose] public section
noncomputable section

open scoped DualNumber

namespace DualNumber

variable {k : Type*} [CommRing k] [IsLocalRing k]

instance (priority := low) localRing : IsLocalRing k[ε] :=
  RingHom.isLocalRing_of_thickening (red k) red_surjective red_nilpotent

instance : IsLocalHom (red k) := .of_surjective _ red_surjective

end DualNumber

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt DualNumber

universe u

variable {X S : Scheme.{u}} {k ℓ : Type u} [CommRing k] [CommRing ℓ]
    [IsLocalRing k] [IsLocalRing ℓ]
    {f : X ⟶ S} {x : X.pt k} {y : X.pt ℓ}

namespace Tangent

def dualPt (v : f.Tangent x) : X.pt k[ε] :=
  (X.ptOs x.support).map v.dualHom

variable (v : f.Tangent x)

@[simp]
lemma map_red_dualPt : v.dualPt.map (red k) = x := by
  rw [dualPt, map_map, RingHom.Tangent.red_comp_dualHom, ptOs_map_evalOs]

@[simp]
lemma support_dualPt : v.dualPt.support = x.support := by
  rw [← support_map _ (red k), map_red_dualPt]

lemma pt_dualPt : f.pt v.dualPt = (f.pt x).map (algebraMap k _) := by
  rw [dualPt, pt_map, pt_ptOs, map_map, RingHom.Tangent.dualHom_comp,
    ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]

lemma eval_dualPt (s : X.Raw) :
    v.dualPt.eval s = (⟨x.eval s, v.raw s⟩ : k[ε]) := by
  rw [eval_def' _ _ v.support_dualPt]
  unfold dualPt
  erw [evalOs'_ptOs_map]
  rfl

lemma dualPt_injective : Function.Injective (dualPt : f.Tangent x → _) :=
  fun _ _ h ↦ RingHom.Tangent.dualHom_injective (ptOs_map_injective x.support h)

lemma exists_dualPt (d : X.pt k[ε]) (hd : d.map (red k) = x)
    (hf : f.pt d = (f.pt x).map (algebraMap k _)) :
    ∃ v : f.Tangent x, v.dualPt = d := by
  have hs : d.support = x.support := by rw [← support_map d (red k), hd]
  have h1 : (red k).comp (d.evalOs' _ hs) = x.evalOs := by
    apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', hd, ptOs_map_evalOs]
  have h2 : (d.evalOs' _ hs).comp (f.mapOs x.support) =
      (algebraMap k _).comp (x.evalOs.comp (f.mapOs x.support)) := by
    apply ptOs_map_injective
    rw [← map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hf,
      ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]
  obtain ⟨v, hv⟩ := RingHom.Tangent.exists_dualHom _ h1 h2
  exact ⟨v, by rw [dualPt, hv, ptOs_map_evalOs']⟩

lemma zero_dualPt : (0 : f.Tangent x).dualPt = x.map (algebraMap k _) := by
  have hd : (0 : f.Tangent x).dualHom = (algebraMap k _).comp x.evalOs := by
    ext <;> simp
  rw [dualPt, hd, ← map_map, ptOs_map_evalOs]

lemma exists_mapCoeff (e : k →+* ℓ) (hy : x.map e = y) :
    ∃ w : f.Tangent y, w.dualPt = v.dualPt.map (mapCoeff e) := by
  subst y
  apply exists_dualPt
  · rw [map_map, red_comp_mapCoeff, ← map_map, map_red_dualPt]
  · rw [pt_map, pt_dualPt, map_map, mapCoeff_comp_algebraMap, pt_map, map_map]

lemma ext_germOs {v w : f.Tangent x} {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x.support ∈ U)
    (h : ∀ s, v (X.germOs U x.support hx s) = w (X.germOs U x.support hx s)) :
    v = w := by
  refine RingHom.Tangent.dualHom_injective
    ((hU.formallyEtale_germOs hx).formallyUnramified.ext (p := red k) red_nilpotent
      (v.red_comp_dualHom.trans w.red_comp_dualHom.symm) ?_)
  ext <;> simp [h]

/-- Tangent vectors are determined by functions regular even at a
prescribed specialization of the support. -/
lemma ext_of_specializes {v w : f.Tangent x} {p : X} (hp : x.support ⤳ p)
    (h : ∀ s : X.Raw, X.RegAt p s → v.raw s = w.raw s) : v = w := by
  obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show p ∈ (⊤ : X.Opens) from trivial)
  have hx := hp.mem_open U.isOpen hpU
  refine ext_germOs hU hx (fun s ↦ ?_)
  simpa only [raw_apply, X.rawOf_apply s hx] using h _ (X.regOn_rawOf U s p hpU)

def mapCoeffAux (e : k →+* ℓ) (hy : x.map e = y) :=
  (v.exists_mapCoeff e hy).choose

private lemma mapCoeff_raw (e : k →+* ℓ) (hy : x.map e = y)
    (s : X.Raw) (hs : X.RegAt x.support s) :
    (v.mapCoeffAux e hy).raw s = e (v.raw s) := by
  rw [← v.support_dualPt] at hs
  have h := v.dualPt.eval_map_of_reg (mapCoeff e) s hs
  rw [← (v.exists_mapCoeff e hy).choose_spec, eval_dualPt, eval_dualPt] at h
  exact congrArg TrivSqZeroExt.snd h

end Tangent

/-- Extend coefficients of tangent vectors. -/
def tangentMap (f : X ⟶ S) (e : k →+* ℓ) (hy : x.map e = y) :
    f.Tangent x →ₛₗ[e] f.Tangent y where
  toFun v := v.mapCoeffAux e hy
  map_add' v w := Tangent.ext_of_specializes (hy ▸ specializes_support_map x e)
    (fun s hs ↦ by simp [Tangent.mapCoeff_raw, hs])
  map_smul' c v := Tangent.ext_of_specializes (hy ▸ specializes_support_map x e)
    (fun s hs ↦ by simp [Tangent.mapCoeff_raw, hs])

lemma tangentMap_dualPt (e : k →+* ℓ) (hy : x.map e = y) (v : f.Tangent x) :
    (f.tangentMap e hy v).dualPt = v.dualPt.map (mapCoeff e) :=
  (v.exists_mapCoeff e hy).choose_spec

lemma tangentMap_raw_of_reg (e : k →+* ℓ) (hy : x.map e = y)
    (v : f.Tangent x) (s : X.Raw) (hs : X.RegAt x.support s) :
    (f.tangentMap e hy v).raw s = e (v.raw s) :=
  Tangent.mapCoeff_raw v e hy s hs

lemma tangentMap_raw_of_support_eq (e : k →+* ℓ) (hy : x.map e = y) (h : y.support = x.support)
    (v : f.Tangent x) (s : X.Raw) :
    (f.tangentMap e hy v).raw s = e (v.raw s) := by
  obtain ⟨t, ht, he⟩ := X.exists_regAt (s x.support)
  have he' : t y.support = s y.support := by rw [h]; exact he
  simpa only [Tangent.raw_apply, he', he] using tangentMap_raw_of_reg e hy v t ht

lemma tangentMap_raw (e : k →+* ℓ) [IsLocalHom e] (hy : x.map e = y)
    (v : f.Tangent x) (s : X.Raw) :
    (f.tangentMap e hy v).raw s = e (v.raw s) :=
  tangentMap_raw_of_support_eq e hy (hy ▸ x.support_map e) v s

lemma tangentMap_id (v : f.Tangent x) :
    f.tangentMap (RingHom.id k) x.map_id v = v :=
  Tangent.ext_regAt fun s hs ↦ tangentMap_raw_of_reg _ _ v s hs

lemma tangentMap_tangentMap {m : Type u} [CommRing m] [IsLocalRing m] {z : X.pt m}
    (e : k →+* ℓ) (hy : x.map e = y) (d : ℓ →+* m) (hz : y.map d = z)
    (v : f.Tangent x) :
    f.tangentMap d hz (f.tangentMap e hy v) =
      f.tangentMap (d.comp e) (by rw [← map_map, hy, hz]) v := by
  have h : y.support ⤳ x.support := hy ▸ specializes_support_map x e
  refine Tangent.ext_of_specializes
    ((hz ▸ specializes_support_map y d : z.support ⤳ y.support).trans h) fun s hs ↦ ?_
  obtain ⟨U, hxU, hsU⟩ := hs.exists_regOn
  rw [tangentMap_raw_of_reg _ _ _ s (hsU _ (h.mem_open U.isOpen hxU)),
    tangentMap_raw_of_reg _ _ _ s hs, tangentMap_raw_of_reg _ _ _ s hs]
  rfl

lemma tangentMap_injective (e : k →+* ℓ) (he : Function.Injective e)
    (hy : x.map e = y) : Function.Injective (f.tangentMap e hy) := fun _ _ h ↦
  Tangent.ext_regAt fun s hs ↦ he (by
    rw [← tangentMap_raw_of_reg e hy _ s hs, h, tangentMap_raw_of_reg e hy _ s hs])

instance (priority := low) finite_tangent (f : X ⟶ S) [LocallyOfFiniteType f]
    [IsNoetherianRing k] (x : X.pt k) : Module.Finite k (f.Tangent x) :=
  RingHom.Tangent.finite (show (f.mapOs x.support).EssFiniteType from
    LocallyOfFiniteType.stalkMap _ _) _

namespace Tangent

/-- Specify the stalk point, transporting the tangent space. -/
def atEquiv (p : X) (h : x.support = p) (a : X.Os p →+* k) (ha : x.evalOs' p h = a) :
    f.Tangent x ≃ₗ[k] (f.mapOs p).Tangent a := by
  subst a p
  exact LinearEquiv.refl _ _

lemma atEquiv_raw (p : X) (h : x.support = p) (a : X.Os p →+* k)
    (ha : x.evalOs' p h = a) (v : f.Tangent x) (s : X.Raw) :
    atEquiv p h a ha v (s p) = v.raw s := by
  subst a p; rfl

end Tangent

open scoped TensorProduct

section fieldExtension

variable {K : Type u} [Field K] [Algebra K ℓ] {x : X.pt K}

lemma exists_tangentBaseChange_of_ess
    (hf : (f.mapOs x.support).EssFiniteType) (hy : x.map (algebraMap K ℓ) = y) :
    ∃ e : ℓ ⊗[K] f.Tangent x ≃ₗ[ℓ] f.Tangent y,
      ∀ c v, e (c ⊗ₜ[K] v) = c • f.tangentMap _ hy v := by
  have hs : y.support = x.support := hy ▸ x.support_map _
  have ha : y.evalOs' _ hs = (algebraMap K ℓ).comp x.evalOs := by
    subst y
    exact x.evalOs'_map _ _ rfl hs
  obtain ⟨e, he⟩ := RingHom.Tangent.exists_baseChange (ℓ := ℓ) hf x.evalOs
  refine ⟨e.trans (Tangent.atEquiv x.support hs _ ha).symm, fun c v ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq, he]
  apply RingHom.Tangent.ext
  intro t
  obtain ⟨s, _, rfl⟩ := X.exists_regAt t
  rw [Tangent.atEquiv_raw, Tangent.smul_raw, tangentMap_raw]
  rfl

def tangentBaseChange (f : X ⟶ S) [LocallyOfFiniteType f]
    (hy : x.map (algebraMap K ℓ) = y) :
    ℓ ⊗[K] f.Tangent x ≃ₗ[ℓ] f.Tangent y :=
  (exists_tangentBaseChange_of_ess (f := f) (LocallyOfFiniteType.stalkMap f _) hy).choose

@[simp] lemma tangentBaseChange_tmul [LocallyOfFiniteType f]
    (hy : x.map (algebraMap K ℓ) = y) (c : ℓ) (v : f.Tangent x) :
    f.tangentBaseChange hy (c ⊗ₜ[K] v) = c • f.tangentMap _ hy v :=
  (exists_tangentBaseChange_of_ess (f := f) (LocallyOfFiniteType.stalkMap f _)
    hy).choose_spec c v

end fieldExtension

lemma tangentMap_basis [LocallyOfFiniteType f] {K : Type u} [Field K] {x : X.pt K}
    (e : K →+* ℓ) (hy : x.map e = y) {ι : Type*}
    (b : Module.Basis ι K (f.Tangent x)) :
    ∃ b' : Module.Basis ι ℓ (f.Tangent y), ∀ i, b' i = f.tangentMap e hy (b i) := by
  let := e.toAlgebra
  exact ⟨(b.baseChange ℓ).map (f.tangentBaseChange hy), fun i ↦ by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, tangentBaseChange_tmul, one_smul]
    rfl⟩

section square

variable {Y T : Scheme.{u}} {g : Y ⟶ T} {w : Y.pt k}

lemma dPt_dualPt (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = w) (v : f.Tangent x) :
    (a.dPt b h e v).dualPt = a.pt v.dualPt := by
  subst w
  apply eq_of_eval _ _ (by rw [Tangent.support_dualPt, support_pt, support_pt,
    Tangent.support_dualPt])
  intro s
  rw [Tangent.eval_dualPt, eval_pt, dPt_raw, eval_pt, Tangent.eval_dualPt]

lemma dPt_tangentMap {z : Y.pt ℓ}
    (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (hx : a.pt x = w) (hy : a.pt y = z)
    (e : k →+* ℓ) (he : x.map e = y) (v : f.Tangent x) :
    a.dPt b h hy (f.tangentMap e he v) =
      g.tangentMap e (by rw [← hx, ← pt_map, he, hy]) (a.dPt b h hx v) := by
  apply Tangent.dualPt_injective
  rw [dPt_dualPt, tangentMap_dualPt, tangentMap_dualPt, dPt_dualPt, pt_map]


omit [IsLocalRing k] in
private lemma pb_ext {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p q : X.pt k} (h : a.pt p = a.pt q) (h' : f.pt p = f.pt q) : p = q :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom h'))

omit [IsLocalRing k] in
private lemma pb_dual {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p : Y.pt k[ε]} {q : S.pt k[ε]} (hp : p.map (red k) = a.pt x)
    (hq : q.map (red k) = f.pt x) (he : g.pt p = b.pt q) :
    ∃ d : X.pt k[ε], d.map (red k) = x ∧ a.pt d = p ∧ f.pt d = q := by
  let d : X.pt k[ε] := ⟨sq.lift _ _ (congrArg Scheme.pt.hom he)⟩
  have ha : a.pt d = p := Scheme.pt.ext (sq.lift_fst ..)
  have hf : f.pt d = q := Scheme.pt.ext (sq.lift_snd ..)
  exact ⟨d, pb_ext sq (by rw [pt_map, ha, hp]) (by rw [pt_map, hf, hq]), ha, hf⟩

lemma bijective_dPt_of_isPullback {a : X ⟶ Y} {b : S ⟶ T}
    (sq : IsPullback a f g b) (hx : a.pt x = w) :
    Function.Bijective (a.dPt b sq.w hx) := by
  subst w
  constructor
  · intro v t e
    apply Tangent.dualPt_injective
    exact pb_ext sq
      (by simpa only [dPt_dualPt] using congrArg Tangent.dualPt e)
      (by rw [Tangent.pt_dualPt, Tangent.pt_dualPt])
  · intro v
    have hc : (red k).comp (algebraMap k _) = RingHom.id _ :=
      RingHom.ext red_algebraMap
    obtain ⟨d, hd, ha, hf⟩ := pb_dual sq v.map_red_dualPt
      (q := (f.pt x).map (algebraMap k _)) (by rw [map_map, hc, map_id])
      (by rw [Tangent.pt_dualPt, pt_map, ← pt_comp, ← pt_comp, sq.w])
    obtain ⟨w, rfl⟩ := Tangent.exists_dualPt d hd hf
    exact ⟨w, Tangent.dualPt_injective (by rw [dPt_dualPt, ha])⟩

/-- Differential with the identity as base map. -/
def relD (a : X ⟶ Y) {f : X ⟶ S} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) : f.Tangent x →ₗ[k] g.Tangent w :=
  a.dPt (𝟙 S) (h.trans (Category.comp_id _).symm) hx

@[simp]
lemma relD_raw (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) (s : Y.Raw) :
    (a.relD h hx v).raw s = v.raw (a.rawMap s) :=
  dPt_raw ..

lemma relD_dualPt (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) :
    (a.relD h hx v).dualPt = a.pt v.dualPt :=
  dPt_dualPt ..

lemma bijective_prod_relD {a : X ⟶ Y} {b : X ⟶ T} {g : Y ⟶ S} {q : T ⟶ S}
    (sq : IsPullback a b g q)
    (ha : a ≫ g = f) (hb : b ≫ q = f) {z : T.pt k}
    (hw : a.pt x = w) (hz : b.pt x = z) :
    Function.Bijective ((a.relD ha hw).prod (b.relD hb hz)) := by
  subst w z
  constructor
  · intro u v e
    apply Tangent.dualPt_injective
    simp only [LinearMap.prod_apply, Function.prod, Prod.mk.injEq] at e
    exact pb_ext sq
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.1)
      (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e.2)
  · rintro ⟨u, v⟩
    obtain ⟨d, hd, h1, h2⟩ := pb_dual sq u.map_red_dualPt v.map_red_dualPt
      (by rw [Tangent.pt_dualPt, Tangent.pt_dualPt, ← pt_comp, ← pt_comp, sq.w])
    have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
      rw [← ha, pt_comp, h1, Tangent.pt_dualPt, pt_comp]
    obtain ⟨t, rfl⟩ := Tangent.exists_dualPt d hd hf
    refine ⟨t, ?_⟩
    rw [LinearMap.prod_apply, Function.prod, Prod.mk.injEq]
    exact ⟨Tangent.dualPt_injective (by rw [relD_dualPt, h1]),
      Tangent.dualPt_injective (by rw [relD_dualPt, h2])⟩

lemma SmoothAt.surjective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.SmoothAt x.support) :
    Function.Surjective (a.relD h hx) := by
  subst w
  intro v
  obtain ⟨d, hd, he⟩ := ha.lift (p := red k) red_surjective red_nilpotent
    (a := x) rfl v.map_red_dualPt
  have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
    rw [← h, pt_comp, he, Tangent.pt_dualPt, pt_comp]
  obtain ⟨u, rfl⟩ := Tangent.exists_dualPt d hd hf
  exact ⟨u, Tangent.dualPt_injective (by rw [relD_dualPt, he])⟩

lemma injective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : (a.mapOs x.support).FormallyUnramified) :
    Function.Injective (a.relD h hx) := by
  intro u v e
  apply Tangent.dualPt_injective
  exact pt_ext_of_unramCoord Empty.elim (ha.unramCoord _) (p := red k) red_nilpotent
    u.support_dualPt (u.map_red_dualPt.trans v.map_red_dualPt.symm)
    (by simpa only [relD_dualPt] using congrArg Tangent.dualPt e) isEmptyElim

lemma EtaleAt.bijective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.EtaleAt x.support) :
    Function.Bijective (a.relD h hx) :=
  ⟨injective_relD h hx ha.formal.formallyUnramified, ha.smoothAt.surjective_relD h hx⟩

/-- Include vertical tangent vectors. -/
def vertIncl (a : X ⟶ Y) {f : X ⟶ S} (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : a.Tangent x →ₗ[k] f.Tangent x :=
  dPt (𝟙 X) g (by rw [Category.id_comp, h]) (pt_id x)

@[simp] lemma vertIncl_raw (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (v : a.Tangent x) (s : X.Raw) : (a.vertIncl g h x v).raw s = v.raw s := by
  rw [vertIncl, dPt_raw, id_rawMap, RingHom.id_apply]

lemma vertIncl_injective (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : Function.Injective (a.vertIncl g h x) := fun _ _ e ↦
  Tangent.ext_raw fun s ↦ by
    rw [← vertIncl_raw a g h, e, vertIncl_raw]

lemma exact_vertIncl_relD (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (hx : a.pt x = w) :
    Function.Exact (a.vertIncl g h x) (a.relD h hx) := by
  subst w
  intro v
  constructor
  · intro e
    have hd : a.pt v.dualPt = (a.pt x).map (algebraMap k _) := by
      simpa only [relD_dualPt, Tangent.zero_dualPt] using congrArg Tangent.dualPt e
    obtain ⟨t, ht⟩ := Tangent.exists_dualPt v.dualPt v.map_red_dualPt hd
    exact ⟨t, Tangent.dualPt_injective (by rw [vertIncl, dPt_dualPt, pt_id, ht])⟩
  · rintro ⟨t, rfl⟩
    exact Tangent.ext_raw fun s ↦ by simp

end square

variable {ι : Type*}

/-- Take derivatives of the given family of functions. -/
def tangentEval (f : X ⟶ S) (x : X.pt k) (z : ι → X.Os x.support) :
    f.Tangent x →ₗ[k] (ι → k) :=
  RingHom.Tangent.evalPi _ _ z

lemma tangentEval_apply (z : ι → X.Os x.support) (v : f.Tangent x) (i : ι) :
    f.tangentEval x z v i = v (z i) := rfl

lemma Coord.surjective_tangentEval {z : ι → X.Os x.support}
    (h : f.Coord x.support z) : Function.Surjective (f.tangentEval x z) :=
  h.formal.surjective_evalPi _

lemma Chart.bijective_tangentEval {z : ι → X.Os x.support}
    (h : f.Chart x.support z) : Function.Bijective (f.tangentEval x z) :=
  h.formal.bijective_evalPi _

end AlgebraicGeometry.Scheme.Hom
