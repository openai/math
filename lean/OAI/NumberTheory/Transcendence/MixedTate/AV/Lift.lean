module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
import OAI.NumberTheory.Transcendence.Geo.Point.RatPt

/-!
# Lift rational points and tangent vectors by base change

For any Cartesian arrow, contravariant on the base scheme.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k K L R : Type} [Field k] [Field K] [Field L] [CommRing R]

lemma ratMap_injective (G : AGp (Sp k)) (q : (Sp k).pt K) :
    Function.Injective (G.ratMap q) := G.alg.ratMap_injective _

namespace Cart

variable {G H : AGp (Sp k)} {G' H' : AGp (Sp K)} {G'' : AGp (Sp L)}
variable {u : Sp k ⟶ Sp K} {v : Sp K ⟶ Sp L} {s : (Sp k).pt R} {t : (Sp K).pt R}
variable (a : Cart u G G')

/-- Lift rational points. -/
def liftRat : G'.ratPt →+ G.ratPt :=
  (a.pt rfl).symm.toAddMonoidHom.comp (G'.ratMap _)

/-- Lift rational Lie elements. -/
def liftLie : G'.ratLie →ₛₗ[(u.pt (Sp.pt (.id k))).toRingHom] G.ratLie :=
  (a.d rfl).symm.toLinearMap.comp (G'.extend _)

lemma liftRat_injective : Function.Injective a.liftRat :=
  (a.pt rfl).symm.injective.comp (ratMap_injective ..)

@[simp] lemma pt_liftRat {q : (Sp K).pt k} (e : u.pt (Sp.pt (.id k)) = q) (x : G'.ratPt) :
    a.pt e (a.liftRat x) = G'.ratMap q x := by
  subst q; exact (a.pt rfl).apply_symm_apply _

@[simp] lemma pt_ratMap_liftRat (e : u.pt s = t) (x : G'.ratPt) :
    a.pt e (G.ratMap s (a.liftRat x)) = G'.ratMap t x := by
  rw [ratMap, a.pt_map rfl e _ _ (by rw [← Scheme.pt.pt_map]; simpa using e),
    pt_liftRat, map_ratMap]

lemma Comm.pt_liftRat {a : Cart u G G'} {b : Cart u H H'} {f : G ⟶ H} {g : G' ⟶ H'}
    (h : a.Comm b f g) (x : G'.ratPt) :
    f.pt _ (a.liftRat x) = b.liftRat (g.pt _ x) :=
  (b.pt rfl).injective (by rw [h.pt, Cart.pt_liftRat, pt_ratMap, Cart.pt_liftRat])

@[simp] lemma liftMap_pt_liftRat (b : Cart u H H') (g : G' ⟶ H') (x : G'.ratPt) :
    (a.liftMap b g).pt _ (a.liftRat x) = b.liftRat (g.pt _ x) :=
  (a.comm_liftMap b g).pt_liftRat x

lemma liftLie_injective : Function.Injective a.liftLie :=
  (a.d rfl).symm.injective.comp (extend_injective ..)

@[simp] lemma d_liftLie {q : (Sp K).pt k} (e : u.pt (Sp.pt (.id k)) = q) (x : G'.ratLie) :
    a.d e (a.liftLie x) = G'.extend q x := by
  subst q; exact (a.d rfl).apply_symm_apply _

@[simp] lemma d_extend_liftLie [IsLocalRing R] (e : u.pt s = t) (x : G'.ratLie) :
    a.d e (G.extend s (a.liftLie x)) = G'.extend t x := by
  rw [extend, a.d_lieMap rfl e _ _ (by rw [← Scheme.pt.pt_map]; simpa using e),
    d_liftLie, lieMap_extend]

lemma Comm.d_liftLie {a : Cart u G G'} {b : Cart u H H'} {f : G ⟶ H} {g : G' ⟶ H'}
    (h : a.Comm b f g) (x : G'.ratLie) :
    f.d _ (a.liftLie x) = b.liftLie (g.d _ x) :=
  (b.d rfl).injective (by rw [h.d, Cart.d_liftLie, d_extend, Cart.d_liftLie])

@[simp] lemma liftMap_d_liftLie (b : Cart u H H') (g : G' ⟶ H') (x : G'.ratLie) :
    (a.liftMap b g).d _ (a.liftLie x) = b.liftLie (g.d _ x) :=
  (a.comm_liftMap b g).d_liftLie x

@[simp] lemma comp_liftRat (b : Cart v G' G'') (x : G''.ratPt) :
    (a.comp b).liftRat x = a.liftRat (b.liftRat x) :=
  ((a.comp b).pt (Scheme.pt.pt_comp ..)).injective (by
    rw [pt_liftRat, comp_pt _ _ rfl rfl, pt_liftRat, pt_ratMap_liftRat])

@[simp] lemma cast_liftRat {u' : Sp k ⟶ Sp K} (e : u = u') (x : G'.ratPt) :
    (a.cast e).liftRat x = a.liftRat x := by
  subst u'; rfl

@[simp] lemma id_liftRat (x : G.ratPt) : (id G).liftRat x = x := by
  apply ((id G).pt (Scheme.pt.pt_id _)).injective
  rw [pt_liftRat, ratMap_id, id_pt]

@[simp] lemma ofIso_liftRat (i : G ≅ H) (x : H.ratPt) :
    (ofIso i).liftRat x = i.inv.pt _ x := by
  apply ((ofIso i).pt (Scheme.pt.pt_id _)).injective
  rw [pt_liftRat, ratMap_id, ofIso_pt]
  simp

@[simp] lemma iso_pt_liftRat (b : Cart u H G') (x : G'.ratPt) :
    (a.iso b).hom.pt _ (a.liftRat x) = b.liftRat x := by
  simp [(a.comm_iso b).pt_liftRat]

@[simp] lemma baseChange_pt_liftRat (g : G' ⟶ H') (x : G'.ratPt) :
    (g.baseChange u).pt _ ((G'.cart u).liftRat x) = (H'.cart u).liftRat (g.pt _ x) :=
  (comm_baseChange g u).pt_liftRat x

@[simp] lemma comp_liftLie (b : Cart v G' G'') (x : G''.ratLie) :
    (a.comp b).liftLie x = a.liftLie (b.liftLie x) :=
  ((a.comp b).d (Scheme.pt.pt_comp ..)).injective (by
    rw [d_liftLie, comp_d _ _ rfl rfl, d_liftLie, d_extend_liftLie])

@[simp] lemma cast_liftLie {u' : Sp k ⟶ Sp K} (e : u = u') (x : G'.ratLie) :
    (a.cast e).liftLie x = a.liftLie x := by
  subst u'; rfl

@[simp] lemma id_liftLie (x : G.ratLie) : (id G).liftLie x = x := by
  apply ((id G).d (Scheme.pt.pt_id _)).injective
  rw [d_liftLie, extend_id, id_d]

@[simp] lemma ofIso_liftLie (i : G ≅ H) (x : H.ratLie) :
    (ofIso i).liftLie x = i.inv.d _ x := by
  apply ((ofIso i).d (Scheme.pt.pt_id _)).injective
  rw [d_liftLie, extend_id, ofIso_d]
  simp

@[simp] lemma iso_d_liftLie (b : Cart u H G') (x : G'.ratLie) :
    (a.iso b).hom.d _ (a.liftLie x) = b.liftLie x := by
  simp [(a.comm_iso b).d_liftLie]

@[simp] lemma baseChange_d_liftLie (g : G' ⟶ H') (x : G'.ratLie) :
    (g.baseChange u).d _ ((G'.cart u).liftLie x) = (H'.cart u).liftLie (g.d _ x) :=
  (comm_baseChange g u).d_liftLie x

variable {ι : Type*}

/-- Base change of basis on rational Lie. -/
def liftBasis (b : Module.Basis ι K G'.ratLie) : Module.Basis ι k G.ratLie :=
  (extendBasis _ b).map (a.d rfl).symm

@[simp] lemma liftBasis_apply (b : Module.Basis ι K G'.ratLie) (i : ι) :
    a.liftBasis b i = a.liftLie (b i) := by
  rw [liftBasis, Module.Basis.map_apply, extendBasis_apply]
  rfl

@[simp] lemma repr_liftLie (b : Module.Basis ι K G'.ratLie) (x : G'.ratLie) (i : ι) :
    (a.liftBasis b).repr (a.liftLie x) i =
      (u.pt (Sp.pt (.id k))).toRingHom (b.repr x i) := by
  simp [liftBasis]

@[simp] lemma equivFun_liftLie [Finite ι] (b : Module.Basis ι K G'.ratLie)
    (x : G'.ratLie) (i : ι) :
    (a.liftBasis b).equivFun (a.liftLie x) i =
      (u.pt (Sp.pt (.id k))).toRingHom (b.equivFun x i) :=
  repr_liftLie ..

lemma span_liftLie : Submodule.span k (Set.range a.liftLie) = ⊤ := by
  let b := Module.Free.chooseBasis K G'.ratLie
  apply top_unique
  rw [← (a.liftBasis b).span_eq]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨_, (a.liftBasis_apply b i).symm⟩)

section Extend

variable [IsLocalRing R] (e : u.pt s = t) (b : Module.Basis ι K G'.ratLie)

lemma map_extendBasis_liftBasis :
    (extendBasis s (a.liftBasis b)).map (a.d e) = extendBasis t b := by
  ext1; simp

lemma repr_extendBasis_liftBasis (x : G.Lie s) :
    (extendBasis s (a.liftBasis b)).repr x = (extendBasis t b).repr (a.d e x) := by
  rw [← map_extendBasis_liftBasis a e]
  simp

lemma equivFun_extendBasis_liftBasis [Finite ι] (x : G.Lie s) :
    (extendBasis s (a.liftBasis b)).equivFun x = (extendBasis t b).equivFun (a.d e x) :=
  congrArg DFunLike.coe (a.repr_extendBasis_liftBasis e b x)

end Extend

end Cart
end OAI.NumberTheory.Transcendence.AGp

/-! ## Factorization and inversion -/

namespace OAI.NumberTheory.Transcendence.AGp.Cart

variable {S T U : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}
variable {G H : AGp S} {G' H' : AGp T} {G'' H'' : AGp U}

/-- Factor through any intermediate model. -/
lemma exists_factor (a : Cart w G G'') (b : Cart v G' G'') (e : u ≫ v = w) :
    ∃ c : Cart u G G', (c.comp b).cast e = a := by
  subst w
  let c := G'.cart u
  refine ⟨((ofIso (a.iso (c.comp b))).comp c).cast (Category.id_comp _), Cart.ext (SFT.Cart.ext ?_)⟩
  simp only [cast_alg, SFT.Cart.cast_hom, comp_alg, SFT.Cart.comp_hom, Category.assoc]
  simpa using! (a.comm_iso (c.comp b)).alg.eq

lemma comm_cast_iff (a : Cart u G G') (b : Cart u H H') {u' : S ⟶ T}
    (e : u = u') (f : G ⟶ H) (f' : G' ⟶ H') :
    (a.cast e).Comm (b.cast e) f f' ↔ a.Comm b f f' := by subst u'; rfl

@[simp] lemma cast_liftMap (a : Cart u G G') (b : Cart u H H') {u' : S ⟶ T}
    (e : u = u') (f' : G' ⟶ H') :
    (a.cast e).liftMap (b.cast e) f' = a.liftMap b f' := by subst u'; rfl

@[simp] lemma comp_liftMap (a : Cart u G G') (b : Cart u H H')
    (a' : Cart v G' G'') (b' : Cart v H' H'') (f'' : G'' ⟶ H'') :
    (a.comp a').liftMap (b.comp b') f'' = a.liftMap b (a'.liftMap b' f'') :=
  ((a.comm_liftMap ..).trans (a'.comm_liftMap ..)).liftMap_eq

@[simp] lemma id_liftMap (f : G ⟶ H) : (id G).liftMap (id H) f = f :=
  (comm_refl f).liftMap_eq

lemma comm_iff_liftMap (a : Cart u G G') (b : Cart u H H') (f : G ⟶ H) (f' : G' ⟶ H') :
    a.Comm b f f' ↔ a.liftMap b f' = f :=
  ⟨fun h => h.liftMap_eq, by rintro rfl; exact comm_liftMap ..⟩

lemma comm_comp_iff (a : Cart u G G') (b : Cart u H H')
    {a' : Cart v G' G''} {b' : Cart v H' H''}
    {f : G ⟶ H} {f' : G' ⟶ H'} {f'' : G'' ⟶ H''}
    (h : a'.Comm b' f' f'') :
    (a.comp a').Comm (b.comp b') f f'' ↔ a.Comm b f f' := by
  rw [comm_iff_liftMap, comm_iff_liftMap, comp_liftMap, h.liftMap_eq]

/-- Invert a Cartesian arrow over a base isomorphism. -/
def reverse (a : Cart u G G') [IsIso u] : Cart (inv u) G' G :=
  ((id G').exists_factor a (IsIso.inv_hom_id u)).choose

lemma reverse_comp (a : Cart u G G') [IsIso u] :
    (a.reverse.comp a).cast (IsIso.inv_hom_id u) = id G' :=
  ((id G').exists_factor a (IsIso.inv_hom_id u)).choose_spec

@[reassoc (attr := simp)] lemma reverse_alg_hom (a : Cart u G G') [IsIso u] :
    a.reverse.alg.hom ≫ a.alg.hom = 𝟙 _ := by
  simpa using congrArg (fun b => b.alg.hom) a.reverse_comp

@[reassoc (attr := simp)] lemma alg_hom_reverse (a : Cart u G G') [IsIso u] :
    a.alg.hom ≫ a.reverse.alg.hom = 𝟙 _ := by
  apply a.alg.pb.hom_ext <;> simp

lemma comp_reverse (a : Cart u G G') [IsIso u] :
    (a.comp a.reverse).cast (IsIso.hom_inv_id u) = id G :=
  Cart.ext (SFT.Cart.ext (by simp))

variable (a : Cart u G G') (b : Cart u H H') [IsIso u]

lemma Comm.reverse {a : Cart u G G'} {b : Cart u H H'} {f : G ⟶ H} {f' : G' ⟶ H'}
    (h : a.Comm b f f') : a.reverse.Comm b.reverse f' f := by
  rw [← comm_comp_iff _ _ h, ← comm_cast_iff _ _ (IsIso.inv_hom_id u),
    reverse_comp, reverse_comp]
  exact comm_refl f'

@[simp] lemma liftMap_liftMap (f : G ⟶ H) :
    a.liftMap b (a.reverse.liftMap b.reverse f) = f := by
  rw [← comp_liftMap, ← cast_liftMap _ _ (IsIso.hom_inv_id u),
    comp_reverse, comp_reverse, id_liftMap]

@[simp] lemma reverse_liftMap_liftMap (f : G' ⟶ H') :
    a.reverse.liftMap b.reverse (a.liftMap b f) = f :=
  (a.comm_liftMap b f).reverse.liftMap_eq

lemma liftMap_bijective_of_isIso : Function.Bijective (a.liftMap b) :=
  ⟨(Function.LeftInverse.injective (a.reverse_liftMap_liftMap b)),
    fun f => ⟨_, a.liftMap_liftMap b f⟩⟩

lemma liftEnd_bijective_of_isIso : Function.Bijective a.liftEnd :=
  a.liftMap_bijective_of_isIso a

end OAI.NumberTheory.Transcendence.AGp.Cart

namespace OAI.NumberTheory.Transcendence.AGp.Cart

variable {k K : Type} [Field k] [Field K] {G : AGp (Sp k)} {G' : AGp (Sp K)}
variable {u : Sp k ⟶ Sp K} (a : Cart u G G') [IsIso u]

@[simp] lemma reverse_liftRat_liftRat (x : G'.ratPt) :
    a.reverse.liftRat (a.liftRat x) = x := by
  rw [← comp_liftRat, ← cast_liftRat _ (IsIso.inv_hom_id u), reverse_comp, id_liftRat]

@[simp] lemma liftRat_reverse_liftRat (x : G.ratPt) :
    a.liftRat (a.reverse.liftRat x) = x := by
  rw [← comp_liftRat, ← cast_liftRat _ (IsIso.hom_inv_id u), comp_reverse, id_liftRat]

lemma liftRat_bijective_of_isIso : Function.Bijective a.liftRat :=
  ⟨a.liftRat_injective, fun x => ⟨_, a.liftRat_reverse_liftRat x⟩⟩

@[simp] lemma reverse_liftLie_liftLie (x : G'.ratLie) :
    a.reverse.liftLie (a.liftLie x) = x := by
  rw [← comp_liftLie, ← cast_liftLie _ (IsIso.inv_hom_id u), reverse_comp, id_liftLie]

@[simp] lemma liftLie_reverse_liftLie (x : G.ratLie) :
    a.liftLie (a.reverse.liftLie x) = x := by
  rw [← comp_liftLie, ← cast_liftLie _ (IsIso.hom_inv_id u), comp_reverse, id_liftLie]

lemma liftLie_bijective_of_isIso : Function.Bijective a.liftLie :=
  ⟨a.liftLie_injective, fun x => ⟨_, a.liftLie_reverse_liftLie x⟩⟩

end OAI.NumberTheory.Transcendence.AGp.Cart
