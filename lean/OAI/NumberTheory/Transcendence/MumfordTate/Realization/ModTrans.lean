module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers
public import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB
public import OAI.NumberTheory.Transcendence.Deep.Et.CellCont
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-!
# Galois transport on finite Betti cohomology

Given a pair of embeddings and a Galois element taking one to the other,
Galois transport on finite-coefficient Betti cohomology via comparison
at the geometric fibers over `qbar`. Basic compatibilities.

The definitions are total: zero outside the notational scope (embedding
compatibility), and with putative isomorphisms inverted by zero if they
are not isomorphisms. Theorems ensure genuine comparison in the cases
used (nonzero modulus).
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Function Module

namespace OAI.NumberTheory.Transcendence.Cell

open MumfordTate

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx

section
variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

open Classical in
/-- Inverse linear map, zero when not invertible. -/
def linInv₀ (f : M →ₗ[R] N) : N →ₗ[R] M :=
  if h : Bijective f then (LinearEquiv.ofBijective f h).symm else 0

lemma apply_linInv₀ {f : M →ₗ[R] N} (h : Bijective f) (x) : f (linInv₀ f x) = x := by
  rw [linInv₀, dite_eq_left h]
  exact (LinearEquiv.ofBijective f h).apply_symm_apply x
end

section Finite

variable {k : Type} [Field k] (X : Cell (SchFT k)) (s : (Sp k).pt ℂ) (m : ℕ) (i : ℤ)

/-- Betti-to-étale comparison for finite coefficients (use over alg. closed base). -/
def BETn : X.HB s (ZMod m) i →ₗ[ZMod m] X.Het (ZMod m) i :=
  linInv₀
    { X.EB s (ZMod m) i with
      map_smul' := X.EB_smul s (ZMod m) i }

variable [ArtinKit] [NeZero m] [IsAlgClosed k]

lemma EB_BETn (x) : X.EB s (ZMod m) i (X.BETn s m i x) = x := by
  let f : X.Het (ZMod m) i →ₗ[ZMod m] X.HB s (ZMod m) i :=
    { X.EB s (ZMod m) i with map_smul' := X.EB_smul s (ZMod m) i }
  exact apply_linInv₀ (f := f) (ArtinKit.EB X s m i) x

attribute [irreducible] BETn

lemma BETn_EB (x) : X.BETn s m i (X.EB s (ZMod m) i x) = x :=
  (ArtinKit.EB X s m i).1 (X.EB_BETn ..)

lemma bijective_BETn : Bijective (X.BETn s m i) :=
  ⟨(LeftInverse.injective (X.EB_BETn s m i)), RightInverse.surjective (X.BETn_EB s m i)⟩

lemma BETn_coeffB {n : ℕ} [NeZero n] (f : ZMod m →+* ZMod n) (x) :
    X.BETn s n i (X.coeffB s i f x) =
      X.postEX (SFT.forget _) i f.toAddMonoidHom (X.BETn s m i x) := by
  apply (ArtinKit.EB X s n i).1
  rw [EB_BETn, EB_post, EB_BETn]
  rfl

lemma BETn_pullB {Y : Cell (SchFT k)} (f : X ⟶ Y) (x) :
    X.BETn s m i (pullB s (ZMod m) i f x) =
      pullEX (SFT.forget _) (ZMod m) i f (Y.BETn s m i x) := by
  apply (ArtinKit.EB X s m i).1
  rw [EB_BETn, EB_pullEX, EB_BETn]

variable {X s}

lemma Along.BETn_pullB {l : Type} [Field l] [IsAlgClosed l] {Y : Cell (SchFT l)}
    {u : Sp k ⟶ Sp l} {t : (Sp l).pt ℂ}
    (f : Along X Y u) (h : u.pt s = t) (x) :
    X.BETn s m i (f.pullB (ZMod m) i h x) = f.pullHet (ZMod m) i (Y.BETn t m i x) := by
  apply (ArtinKit.EB X s m i).1
  rw [EB_BETn, f.EB_pullHet _ _ h, EB_BETn]

end Finite

variable {k : Type} [Field k] (X : Cell (SchFT k)) {s t u : k →+* ℂ}

/-- Comparison with geometric étale cohomology (finite coefficients). -/
def geomBETn (hs : LandsIn s qbar) (m : ℕ) (i : ℤ) :
    X.HB (Sp.pt s) (ZMod m) i →ₗ[ZMod m] (X.bch (Sp.map hs.lift)).Het (ZMod m) i :=
  (X.bch _).BETn qbarPt m i ∘ₗ (X.bc _).pullB (ZMod m) i hs.pt_lift

open Classical in
/-- Galois transport. Use when embeddings have algebraic values, σ takes s to t, and m ≠ 0. -/
def modTrans (s t : k →+* ℂ) (σ : GQ) (m : ℕ) (i : ℤ) :
    X.HB (Sp.pt s) (ZMod m) i →ₗ[ZMod m] X.HB (Sp.pt t) (ZMod m) i :=
  if hs : LandsIn s qbar then
    if ht : LandsIn t qbar then
      if h : ∀ a, σ (hs.lift a) = ht.lift a then
        linInv₀ (X.geomBETn ht m i) ∘ₗ
          (X.geomAlong σ h).pullHet (ZMod m) i ∘ₗ X.geomBETn hs m i
      else 0
    else 0
  else 0

variable [ArtinKit] (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (h : ∀ a, σ (hs.lift a) = ht.lift a)
variable (m : ℕ) [NeZero m] (i : ℤ)

lemma bijective_geomBETn : Bijective (X.geomBETn hs m i) :=
  ((X.bch _).bijective_BETn qbarPt m i).comp ((X.isCart_bc _).bijective_pullB _ i hs.pt_lift)

lemma geomBETn_modTrans (x) :
    X.geomBETn ht m i (X.modTrans s t σ m i x) =
      (X.geomAlong σ h).pullHet (ZMod m) i (X.geomBETn hs m i x) := by
  rw [modTrans, dite_eq_left hs, dite_eq_left ht, dite_eq_left h]
  exact apply_linInv₀ (X.bijective_geomBETn ht m i) _

attribute [irreducible] modTrans

include hs in
lemma modTrans_one : X.modTrans s s 1 m i = LinearMap.id := by
  let f := X.geomAlong 1 (s := hs.lift) (t := hs.lift) (fun _ => rfl)
  let A := X.bch (Sp.map hs.lift)
  have g := congrArg (fun a : Along A A (𝟙 _) => a.pullHet (ZMod m) i)
    (X.geomAlong_one (s := hs.lift))
  have e : f.pullHet (ZMod m) i = LinearMap.id :=
    (Along.pullHet_cast (ZMod m) i f Sp.map_id).symm.trans
      (g.trans (Along.pullHet_id (ZMod m) i))
  apply LinearMap.ext
  intro x
  apply (X.bijective_geomBETn hs m i).1
  rw [X.geomBETn_modTrans hs hs (σ := 1) (fun _ => rfl)]
  exact DFunLike.congr_fun e (X.geomBETn hs m i x)

include h in
lemma modTrans_mul (hu : LandsIn u qbar) {τ : GQ} (g : ∀ a, τ (ht.lift a) = hu.lift a) :
    X.modTrans s u (τ * σ) m i =
      X.modTrans t u τ m i ∘ₗ X.modTrans s t σ m i := by
  apply LinearMap.ext
  intro x
  apply (X.bijective_geomBETn hu m i).1
  rw [LinearMap.comp_apply, X.geomBETn_modTrans ht hu g, X.geomBETn_modTrans hs ht h,
    X.geomBETn_modTrans hs hu (σ := τ * σ) (fun a => (congrArg τ (h a)).trans (g a)),
    geomAlong_mul X τ g σ h]
  exact DFunLike.congr_fun (Along.pullHet_comp' (ZMod m) i (X.geomAlong τ g) (X.geomAlong σ h) _)
    (X.geomBETn hs m i x)

include h in
lemma bijective_modTrans : Bijective (X.modTrans s t σ m i) := by
  have e : X.geomBETn ht m i ∘ X.modTrans s t σ m i =
      (X.geomAlong σ h).pullHet (ZMod m) i ∘ X.geomBETn hs m i :=
    funext (X.geomBETn_modTrans hs ht h m i)
  rw [← (X.bijective_geomBETn ht m i).of_comp_iff', e]
  exact ((X.isCart_geomAlong σ h).bijective_pullHet_of_arch qbarPt m i).comp
    (X.bijective_geomBETn hs m i)

include h in
/-- One fiber, two places formula. -/
lemma geomBETn_modTrans' (x) :
    X.geomBETn ht m i (X.modTrans s t σ m i x) =
      (X.bch _).BETn (qbarPtAt σ) m i
        ((X.bc _).pullB (ZMod m) i (qbarPtAt_lift hs ht h) x) := by
  have ha : (Sp.map σ.toAlgHom.toRingHom).pt (qbarPtAt σ) = qbarPt := map_qbarPtAt σ
  rw [X.geomBETn_modTrans hs ht h, geomBETn, LinearMap.comp_apply,
    ← X.geomAlong_comp σ h, Along.pullB_comp' _ _ ha hs.pt_lift,
    (X.geomAlong σ h).BETn_pullB m i ha]

include h in
lemma modTrans_EB (x) :
    X.modTrans s t σ m i (X.EB (Sp.pt s) (ZMod m) i x) =
      X.EB (Sp.pt t) (ZMod m) i x := by
  apply (X.bijective_geomBETn ht m i).1
  rw [X.geomBETn_modTrans' hs ht h, geomBETn, LinearMap.comp_apply,
    ← Along.EB_pullHet, ← Along.EB_pullHet, BETn_EB, BETn_EB]

include h in
lemma modTrans_coeffB {n : ℕ} [NeZero n] (f : ZMod m →+* ZMod n) (x) :
    X.modTrans s t σ n i (X.coeffB (Sp.pt s) i f x) =
      X.coeffB (Sp.pt t) i f (X.modTrans s t σ m i x) := by
  apply (X.bijective_geomBETn ht n i).1
  rw [X.geomBETn_modTrans' hs ht h, geomBETn, LinearMap.comp_apply,
    ← Along.coeffB_pullB, ← Along.coeffB_pullB, BETn_coeffB, BETn_coeffB]
  exact congrArg _ (X.geomBETn_modTrans' hs ht h _ _ _).symm

omit [ArtinKit] in
lemma lifts_qbarPt {v : Sp qbar ⟶ Sp k}
    (gs : v.pt (qbarPtAt σ) = Sp.pt s) (gt : v.pt qbarPt = Sp.pt t) :
    ∃ (hs : LandsIn s qbar) (ht : LandsIn t qbar),
      Sp.map ht.lift = v ∧ ∀ a, σ (hs.lift a) = ht.lift a := by
  let r := (σ⁻¹).toRingHom.comp (Sp.pre v)
  rw [← Sp.map_pre v, Sp.map_pt, qbarPtAt, Sp.toRingHom_pt] at gs
  rw [← Sp.map_pre v, Sp.map_pt, qbarPt, Sp.toRingHom_pt] at gt
  have hs' : (algebraMap qbar ℂ).comp r = s := Sp.ptEquiv.symm.injective gs
  have ht' : (algebraMap qbar ℂ).comp (Sp.pre v) = t := Sp.ptEquiv.symm.injective gt
  have hs := LandsIn.of_lift _ hs'
  have ht := LandsIn.of_lift _ ht'
  refine ⟨hs, ht, ?_⟩
  rw [← hs.eq_lift hs', ← ht.eq_lift ht']
  exact ⟨Sp.map_pre v, fun _ => σ.apply_symm_apply _⟩

variable {X}

lemma Along.BETn_modTrans {v : Sp qbar ⟶ Sp k} {Y : Cell (SchFT qbar)} (f : Along Y X v)
    (gs : v.pt (qbarPtAt σ) = Sp.pt s) (gt : v.pt qbarPt = Sp.pt t) (x) :
    Y.BETn qbarPt m i (f.pullB (ZMod m) i gt (X.modTrans s t σ m i x)) =
      Y.BETn (qbarPtAt σ) m i (f.pullB (ZMod m) i gs x) := by
  obtain ⟨hs, ht, rfl, h⟩ := lifts_qbarPt gs gt
  rw [← f.bc_fac, pullB_lcomp, pullB_lcomp, Cell.BETn_pullB, Cell.BETn_pullB]
  exact congrArg _ (X.geomBETn_modTrans' hs ht h m i x)

include h in
lemma modTrans_pullB {Y : Cell (SchFT k)} (f : X ⟶ Y) (x) :
    X.modTrans s t σ m i (pullB (Sp.pt s) (ZMod m) i f x) =
      pullB (Sp.pt t) (ZMod m) i f (Y.modTrans s t σ m i x) := by
  apply (X.bijective_geomBETn ht m i).1
  rw [X.geomBETn_modTrans' hs ht h, geomBETn, LinearMap.comp_apply,
    ← Along.pullB_rcomp, ← Along.pullB_rcomp, Along.BETn_modTrans _ _ _ (qbarPtAt_lift hs ht h)]

include h in
lemma Along.modTrans_pullB {l : Type} [Field l] {Y : Cell (SchFT l)}
    {v : Sp k ⟶ Sp l} (f : Along X Y v) {s' t' : l →+* ℂ}
    (gs : v.pt (Sp.pt s) = Sp.pt s') (gt : v.pt (Sp.pt t) = Sp.pt t') (x) :
    X.modTrans s t σ m i (f.pullB (ZMod m) i gs x) =
      f.pullB (ZMod m) i gt (Y.modTrans s' t' σ m i x) := by
  apply (X.bijective_geomBETn ht m i).1
  rw [X.geomBETn_modTrans' hs ht h, geomBETn, LinearMap.comp_apply,
    ← pullB_comp' _ _ _ _ _ rfl, ← pullB_comp' _ _ _ _ _ rfl,
    Along.BETn_modTrans _ _ _ (pt_comp' (qbarPtAt_lift hs ht h) gs rfl)]

include h in
lemma modTrans_single_const (V : SchFT k) (a : ZMod m) :
    (single V).modTrans s t σ m 0
      ((singleB (Sp.pt s) _ 0 V).symm (Betti.constClass _ a)) =
      (singleB (Sp.pt t) _ 0 V).symm (Betti.constClass _ a) := by
  have e (b : (Sp k).pt ℂ) :
      (singleB b _ 0 V).symm (Betti.constClass _ a) =
        (single V).EB b (ZMod m) 0
          ((singleEX (SFT.forget _) _ 0 V).symm (Et.constClass _ a)) := by
    apply (singleB ..).injective
    rw [LinearEquiv.apply_symm_apply, ← EB_singleEX, LinearEquiv.apply_symm_apply]
    exact (Arch.EB_constClass V b a).symm
  rw [e, e, modTrans_EB _ hs ht h]

lemma BETn_shiftB {l : Type} [Field l] [IsAlgClosed l] (Y : Cell (SchFT l))
    (b : (Sp l).pt ℂ) {d j i : ℤ} (e : d + j = i) (x) :
    Y.BETn b m j (Y.shiftB b (ZMod m) e x) =
      Y.shiftEX (SFT.forget _) (ZMod m) e ((Y.shift d).BETn b m i x) := by
  apply (ArtinKit.EB Y b m j).1
  rw [EB_BETn, EB_shiftEX, EB_BETn]

variable (X)

include h in
lemma modTrans_shiftB {d j i : ℤ} (e : d + j = i) (x) :
    X.modTrans s t σ m j (X.shiftB (Sp.pt s) (ZMod m) e x) =
      X.shiftB (Sp.pt t) (ZMod m) e ((X.shift d).modTrans s t σ m i x) := by
  apply (X.bijective_geomBETn ht m j).1
  rw [X.geomBETn_modTrans' hs ht h, geomBETn, LinearMap.comp_apply,
    ← Along.shiftB_pullB, ← Along.shiftB_pullB, BETn_shiftB, BETn_shiftB,
    Along.BETn_modTrans _ _ _ (qbarPtAt_lift hs ht h)]

include h in
lemma modTrans_unitB (a : ZMod m) :
    (single (SFT.base _)).modTrans s t σ m 0 (unitB (Sp.pt s) (ZMod m) a) =
      unitB (Sp.pt t) (ZMod m) a := by
  have g (b : (Sp k).pt ℂ) := congrArg (singleB b _ 0 _).symm (singleB_unitB b _ a)
  simp only [LinearEquiv.symm_apply_apply] at g
  rw [g, g, modTrans_single_const hs ht h]

omit [ArtinKit] in
lemma value_singleB_eq {S T : Scheme.{0}} {b : S.pt ℂ} {c : T.pt ℂ} {u : S ⟶ T}
    (bc : u.pt b = c) {R : Type} [Ring R] {Y : SFT T}
    (f : (SFT.base S).X ⟶ Y.X) (hf : f ≫ Y.π = (SFT.base S).π ≫ u)
    (y : Y.pt c) (hy : y.val = f.pt (SFT.basePt b).val)
    (x) :
    Betti.value y (singleB c R 0 Y x) =
      (unitB b R).symm ((Along.single u f hf).pullB R 0 bc x) := by
  obtain rfl : y = SFT.anAlong u bc f hf (SFT.basePt b) := Subtype.ext hy
  rw [← Betti.value_pull]
  rw [← Betti.pullH_apply, ← Along.singleB_pullB]
  generalize ((Along.single u f hf).pullB R 0 bc x) = j
  obtain ⟨a, rfl⟩ := (unitB b R).surjective j
  rw [singleB_unitB, Betti.value_constClass, LinearEquiv.symm_apply_apply]

include h in
lemma value_modTrans (V : SchFT k) (p : V.pt (Sp.pt hs.lift))
    (b : V.pt (Sp.pt s)) (c : V.pt (Sp.pt t))
    (hb : b.val = p.val.map (algebraMap qbar ℂ))
    (hc : c.val = p.val.map ((algebraMap qbar ℂ).comp σ.toRingHom)) (x) :
    Betti.value c (singleB _ (ZMod m) 0 V ((single V).modTrans s t σ m 0 x)) =
      Betti.value b (singleB _ (ZMod m) 0 V x) := by
  let j := algebraMap qbar ℂ
  have hs' : LandsIn j qbar := LandsIn.of_lift (RingHom.id _) rfl
  have ht' : LandsIn (j.comp σ.toRingHom) qbar := LandsIn.of_lift σ.toRingHom rfl
  have h' : ∀ a, σ (hs'.lift a) = ht'.lift a := by
    intro a
    apply Subtype.ext; rfl
  have g : (Sp.map hs.lift).pt (Sp.pt (j.comp σ.toRingHom)) = Sp.pt t := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    congr 1
    exact RingHom.ext fun a => congrArg j (h a)
  let f : (SFT.base (Sp qbar)).X ⟶ V.X := p.val.hom
  have hf : f ≫ V.π = (SFT.base (Sp qbar)).π ≫ Sp.map hs.lift := by
    change p.val.hom ≫ V.π = 𝟙 _ ≫ _
    rw [Category.id_comp]
    exact congrArg Scheme.pt.hom p.property
  rw [value_singleB_eq g f hf c hc, value_singleB_eq hs.pt_lift f hf b hb,
    ← Along.modTrans_pullB hs' ht' h' _ _ _ hs.pt_lift g]
  apply (unitB _ _).injective
  rw [LinearEquiv.apply_symm_apply, ← modTrans_unitB hs' ht' h', LinearEquiv.apply_symm_apply]

open Filter Topology

variable [EtCellContinuous.{0}]

include hs ht in
lemma isLocallyConstant_modTrans_comp {T : Type*} [TopologicalSpace T] {f : T → GQ}
    (hf : Continuous f) (h : ∀ j a, f j (hs.lift a) = ht.lift a) (x) :
    IsLocallyConstant (fun j => X.modTrans s t (f j) m i x) := by
  obtain ⟨A, hA⟩ := (X.isCart_bc (Sp.map hs.lift)).finite_act_pullHet (X.geomBETn hs m i x)
  rw [IsLocallyConstant.iff_exists_open]
  intro j
  have he : ∀ᶠ j' in 𝓝 j, ∀ a : A, f j' a = f j a := eventually_all.mpr fun a =>
    continuous_krull_iff.mp hf a (Algebra.IsAlgebraic.isAlgebraic _) j
  obtain ⟨U, hU, oU, mU⟩ := mem_nhds_iff.mp he
  refine ⟨U, oU, mU, fun j' hj' => ?_⟩
  let σ := (f j)⁻¹ * f j'
  have fix (a) (e : f j' a = f j a) : σ a = a :=
    (congrArg (f j).symm e).trans ((f j).symm_apply_apply a)
  have hsigma a := fix _ ((h j' a).trans (h j a).symm)
  have hx : X.modTrans s s σ m i x = x := by
    apply (X.bijective_geomBETn hs m i).1
    rw [X.geomBETn_modTrans hs hs hsigma]
    exact hA _ (geom_comp σ hsigma) fun a ha => fix _ (hU hj' ⟨a, ha⟩)
  have ee : f j' = f j * σ := (mul_inv_cancel_left _ _).symm
  rw [ee, X.modTrans_mul hs hs hsigma m i ht (h j), LinearMap.comp_apply, hx]

include hs in
lemma isLocallyConstant_modTrans {K : IntermediateField ℚ ℂ} (hK : LandsIn s K) (x) :
    IsLocallyConstant (fun σ : GK K => X.modTrans s s σ.val m i x) :=
  X.isLocallyConstant_modTrans_comp hs hs m i continuous_subtype_val
    (fun σ => DFunLike.congr_fun (hs.gal σ hK)) x

end OAI.NumberTheory.Transcendence.Cell
