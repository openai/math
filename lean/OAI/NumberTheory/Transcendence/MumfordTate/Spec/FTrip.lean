module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FProfiles
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Betti.IntegralGL

/-! # Marked travel

For a smooth projective family over a chart, mark a degree by an
integral Betti basis at the anchor. Transport it along paths. This
gives the Hodge part of our panorama systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open AlgebraicGeometry Cell Curves Betti CategoryTheory Module Matrix Groups

local notation "Ipt" => Sp.pt (RingHom.id ℂ)

variable {r : ℕ}

structure Study (c : Chart r) where
  X : SchFT c.R
  good : UniformFamily X
  Y (x : c.U) : SchFT ℂ
  cart (x : c.U) : SFT.Cart (Sp.map (c.ev x)) (Y x) X

namespace Study

variable {c : Chart r} (S : Study c) {x y z : c.U}

abbrev total := single S.X

abbrev fiber (x) := single (S.Y x)

abbrev localize (x) := Along.singleCart (S.cart x)

lemma cartesian (x) : (S.localize x).IsCart := Along.isCart_singleCart _

lemma proper : IsProper S.X.π :=
  have := S.good.projective
  IsProjective.isProper _

lemma smooth (x) : Smooth (S.Y x).π := (S.good.cart (S.cart x)).smooth

lemma projective (x) : IsProjective (S.Y x).π := (S.good.cart (S.cart x)).projective

lemma point (x : c.U) : (Sp.map (c.ev x)).pt Ipt = c.base x := by
  rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]; rfl

variable (D : Type) [Ring D] (i : ℤ)

def loc (x : c.U) : S.total.HB (c.base x) D i ≃ₗ[D] (S.fiber x).HB Ipt D i :=
  (S.cartesian x).pullBEquiv D i (point x)

variable [StiffGeometry]

lemma stiff : S.total.Stiff (SFT.anOver _) c.base :=
  stiff_of_smooth _ _ (fun _ => S.proper) (fun _ => S.good.smooth)

def trip (p : πpath x y) : (S.fiber x).HB Ipt D i ≃ₗ[D] (S.fiber y).HB Ipt D i :=
  (S.loc D i x).symm.trans ((S.stiff.tr D i p).trans (S.loc D i y))

lemma trip_loc (p : πpath x y) (a) :
    S.trip D i p (S.loc D i x a) = S.loc D i y (S.stiff.tr D i p a) := by
  rw [trip, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

lemma trip_trans (p : πpath x y) (q : πpath y z) (a) :
    S.trip D i (p.trans q) a = S.trip D i q (S.trip D i p a) := by
  obtain ⟨a,rfl⟩ := (S.loc D i x).surjective a
  rw [trip_loc, trip_loc, trip_loc, Stiff.tr_trans_apply]

section cast

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']

omit [StiffGeometry] in
lemma cast_loc (a) :
    (S.fiber x).castB Ipt i A A' (S.loc A i x a) =
      S.loc A' i x (S.total.castB (c.base x) i A A' a) :=
  (S.localize x).postS_pullB i (point x) (algebraMap A A').toAddMonoidHom a

lemma cast_trip (p : πpath x y) (a) :
    (S.fiber y).castB Ipt i A A' (S.trip A i p a) =
      S.trip A' i p ((S.fiber x).castB Ipt i A A' a) := by
  obtain ⟨a,rfl⟩ := (S.loc A i x).surjective a
  rw [trip_loc, cast_loc, cast_loc, trip_loc]
  exact congrArg (S.loc A' i y) (S.stiff.postS_tr A i (algebraMap A A').toAddMonoidHom p a)

end cast

section sample

variable {T : Type} [TopologicalSpace T] (f : C(T,c.U))

def sample (t : T) {x : c.U} (h : f t = x) :
    S.total.probeB (c.base.comp f) D i →ₗ[D] (S.fiber x).HB Ipt D i :=
  (S.loc D i x).toLinearMap ∘ₗ S.total.evB D i (c.base.comp f) t (congrArg c.base h)

lemma bijective_sample [CompactSpace T] [T2Space T]
    (t : T) (col : Collapses t) (h : f t = x) :
    Function.Bijective (S.sample D i f t h) :=
  (S.loc D i x).bijective.comp (S.stiff.bijective D i f t col (congrArg c.base h))

open scoped unitInterval

lemma sample_trip (q : C(I,T)) {t t' : T} (a0 : q 0 = t) (a1 : q 1 = t')
    (h : f t = x) (h' : f t' = y) (p : Path x y) (hp : ∀ u, f (q u) = p u) (a) :
    S.trip D i (.mk p) (S.sample D i f t h a) =
      S.sample D i f t' h' a := by
  rw [sample, LinearMap.comp_apply, LinearEquiv.coe_coe, trip_loc]
  exact congrArg (S.loc D i y) (S.stiff.tr_ev D i p (c.base.comp f) q
    (fun u => congrArg c.base (hp u)) a0 a1 a)

end sample

structure Mark (i : ℤ) (n : Type) where
  b : Basis n ℚ ((S.fiber c.a).HB Ipt ℚ i)
  integral : (S.fiber c.a).IntegralBasis Ipt i b

omit [StiffGeometry] in
lemma exists_mark [HBFinite] : ∃ N, Nonempty (S.Mark i (Fin N)) := by
  obtain ⟨N,b,h⟩ := (S.fiber c.a).exists_integralBasis Ipt i
  exact ⟨N,⟨b,h⟩⟩

namespace Mark

variable {S i} {n : Type} (M : S.Mark i n)
  {x : c.U} (p : πpath c.a x) (δ : πpath c.a c.a)

def basis : Basis n ℚ ((S.fiber x).HB Ipt ℚ i) :=
  M.b.map (S.trip ℚ i p)

lemma basis_apply (j) : M.basis p j = S.trip ℚ i p (M.b j) :=
  M.b.map_apply ..

def frame [Geo.Comparison] : (S.fiber x).Frames (.id ℂ) i n :=
  .ofB (M.basis p)

variable [DecidableEq n] [Fintype n]

def mon : GL n ℚ := LinearEquiv.toGL M.b M.b (S.trip ℚ i δ)

def loop : GL n ℂ := GeneralLinearGroup.map (algebraMap ℚ ℂ) (M.mon δ)

lemma int_loop : M.loop δ ∈ Set.range (GeneralLinearGroup.map (algebraMap ℤ ℂ)) := by
  obtain ⟨A,h⟩ := M.integral.exists_GL M.integral (S.trip ℤ i δ)
    (S.trip ℤ i δ).surjective (S.trip ℚ i δ) (S.cast_trip i δ)
  exact ⟨A, by rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ, GeneralLinearGroup.map_comp,
    MonoidHom.comp_apply, h]; rfl⟩

lemma mon_expr : Expresses (M.mon δ).val (fun j => S.trip ℚ i δ (M.b j)) M.b :=
  Expresses.toMatrix M.b M.b (S.trip ℚ i δ).toLinearMap

lemma change : (M.basis p).toMatrix (M.basis (δ.trans p)) = (M.mon δ).val := by
  ext j k
  rw [Basis.toMatrix_apply, basis_apply, trip_trans, basis, Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    mon, LinearEquiv.val_toGL, LinearMap.toMatrix_apply]
  rfl

variable [ArchTheory]

def sys : RSys ⊤ HT n where
  P := 1
  T := (M.frame p).hod

lemma loop_hod (t : HT) :
    M.loop δ * (M.sys (δ.trans p)).T t = (M.sys p).T t * M.loop δ := by
  have h := ((archRule_natural ⊤).change .top (M.frame (δ.trans p)) (M.frame p)).comm t
  have e : (M.frame p).b.toMatrix (M.frame (δ.trans p)).b = (M.mon δ).val := M.change p δ
  rw [e] at h
  exact Units.ext h

lemma sys_F : (M.sys p).F id = (M.frame p).F :=
  (M.frame p).arch_F ⊤

/-- Identifies Hodge matrices on specialization. -/
lemma framed {K : Type} [Field K] (s : K →+* ℂ)
    {Y : Cell (SchFT K)} {f : (S.fiber x).Along Y (Sp.map s)} (hf : f.IsCart) :
    ∃ r : Y.Frames s i n, (∀ t, r.hod t = (M.sys p).T t) ∧
      ∀ j, f.pullB ℚ i (Geo.hol_pt_comp (RingHom.id_comp s)) (r.b j) = M.basis p j := by
  let e := hf.pullBEquiv ℚ i (Geo.hol_pt_comp (RingHom.id_comp s))
  let r : Y.Frames s i n := .ofB ((M.basis p).map e.symm)
  have h (j) : f.pullB ℚ i (Geo.hol_pt_comp (RingHom.id_comp s)) (r.b j) = (M.frame p).b j := by
    change e (((M.basis p).map _) _) = _
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]; rfl
  refine ⟨r,fun t => ?_,h⟩
  have hr := ((archRule_natural ⊤).along .top f (RingHom.id_comp s) r (M.frame p)).comm t
  rw [Along.pullMat, LinearMap.toMatrixOver, LinearMap.toMatrix_eq_basisToMatrix,
    Function.comp_def, funext h, Basis.toMatrix_self, Matrix.map_one _ (map_zero (algebraMap ℚ ℂ))
    (map_one _), Matrix.one_mul, Matrix.mul_one] at hr
  exact Units.ext hr

/-! ## Putting together arithmetic and Hodge inputs -/

structure Polar (B : Matrix n n ℂ) : Prop where
  wt {x : c.U} (p : πpath c.a x) : (M.sys p).PureWeight id i
  polarization {x : c.U} (p : πpath c.a x) :
    (M.sys p).IsPolarization weilParam (View.line i) B
  isom (δ : πpath c.a c.a) : (M.loop δ).valᵀ * B * (M.loop δ).val = B

def Varies : Prop := Branchwise (fun _ p => (M.sys p).F id) H.VHS.Horizontal

open Arith.Local

attribute [local instance] View.vpFact

structure Et (G : c.Scene) where
  rho (l : Nat.Primes) : G.view.Γ →* GL n ℚ_[l]
  continuous (l) : Continuous (rho l)
  walk (l) (δ : πpath c.a c.a) :
    rho l (G.view.loop δ) = GeneralLinearGroup.map (algebraMap ℚ ℚ_[l]) (M.mon δ)
  fiber {x : c.U} (p : πpath c.a x) {K : Type} [Field K]
      (s : K →+* ℂ) (φ : c.R →+* K) (h : s.comp φ = c.ev x)
      {Z : SchFT K} (g : SFT.Cart (Sp.map φ) Z S.X) :
    ∃ r : (single Z).Frames s i n, (∀ t, r.hod t = (M.sys p).T t) ∧
      ∀ l σ, r.etAt l σ = rho l (G.dec p s φ h σ)

namespace Et
variable {G : c.Scene} {M} (E : M.Et G)

def pan : G.view.Pan n where
  P := 1
  T
    | .et l g => GeneralLinearGroup.map (stdEmb l) (E.rho l g)
    | .hod _ p t => (M.sys p).T t

lemma pan_loop (l : Nat.Primes) : E.pan.T (.et l (G.view.loop δ)) = M.loop δ := by
  change GeneralLinearGroup.map (stdEmb l) _ = _
  rw [E.walk, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
    show (stdEmb l).comp _ = algebraMap ℚ ℂ from Subsingleton.elim ..]
  rfl

lemma models {B} (h : M.Polar B) (v : M.Varies) : G.Models S.X i E.pan where
  pure := ⟨B, {
    et l := ⟨_, E.continuous l, fun _ => rfl⟩
    mhs _ p := ⟨(M.frame p).mhs, fun _ => rfl, fun _ => GSys.defined_top _⟩
    pure _ q t := h.wt q t
    polarization _ q := h.polarization q
    loop_int _ δ := by rw [pan_loop]; exact M.int_loop δ
    loop_isom _ δ := by rw [pan_loop]; exact h.isom δ
    loop_hod _ δ _ q t := by rw [pan_loop]; exact M.loop_hod q δ t
    horizontal := v
  }⟩
  fiber q _ _ s φ h _ g := by
    obtain ⟨r,h1,h2⟩ := E.fiber q s φ h g
    refine ⟨r,RSys.ext rfl (funext ?_)⟩
    rintro (t|l)
    · exact h1 t
    · rw [Frames.lens_et, h2]; rfl

end Et
end Mark
end Study
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
