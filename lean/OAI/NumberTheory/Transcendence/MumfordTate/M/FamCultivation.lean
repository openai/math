module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamTrial
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Lefschetz.AnalyticMoves
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.An.SNCDense
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamPencil

/-!
# The tame family

We endow the trial geometry with the analytic conditions needed as
a `TameFamily`.

* Take a generic complex pencil: all critical points are Morse, with
  distinct critical values. This by perturbation theory over ℂ
  applied to the affine graph.
* We need more: any two critical points can be joined through the
  critical locus over the total parameter space, while avoiding a
  specified proper closed subset downstairs (in V). For this,
  irreducibility of the universal critical scheme on the affine is
  the key.
* By the tube lemma in `Pencil`, we can choose what to avoid so that
  along these paths, moving a sufficiently small nonzero amount in the
  pencil direction stays good.
* Together with move lemmas and global topology this yields all
  required properties.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Cultivation

open Scheme.Hom Scheme.pt SFT

section

variable {X V' Y W : Scheme.{0}}

private structure Linked (f : X ⟶ V') (g : X.Raw) (U : Set (V'.pt ℂ)) (s : V'.pt ℂ) : Prop where
  mem : s ∈ U
  morse (x) : f.pt x = s → f.Critical x g → f.Morse x g
  inj (x y) : f.pt x = s → f.pt y = s → f.Critical x g → f.Critical y g →
    x.eval g = y.eval g → x = y
  links (x y) : f.pt x = s → f.pt y = s → f.Critical x g → f.Critical y g →
    JoinedIn {z | f.Critical z g ∧ f.pt z ∈ U} x y

variable {f : X ⟶ V'} {g : X.Raw} {U : Set (V'.pt ℂ)}

private lemma Linked.of_map
    {p : Y ⟶ W} (a : Y ⟶ X) (b : W ⟶ V') (e : a ≫ f = p ≫ b)
    (d : ∀ y : Y.pt ℂ, Function.Surjective (a.dPt b e (show a.pt y = _ from rfl)))
    (s : W.pt ℂ)
    (lift : ∀ x, f.pt x = b.pt s → f.Critical x g → ∃ y, p.pt y = s ∧ a.pt y = x)
    (h : Linked p (a.rawMap g) (b.pt ⁻¹' U) s) :
    Linked f g U (b.pt s) where
  mem := h.mem
  morse x ex hx := by
    obtain ⟨y,hy,rfl⟩ := lift _ ex hx
    exact Morse.of_map a b e rfl (d y) (h.morse _ hy (hx.map a b e rfl))
  inj x y ex ey hx hy eq := by
    obtain ⟨z,hz,rfl⟩ := lift _ ex hx
    obtain ⟨w,hw,rfl⟩ := lift _ ey hy
    rw [h.inj z w hz hw (hx.map a b e rfl) (hy.map a b e rfl)
      (by rwa [← eval_pt, ← eval_pt])]
  links x y ex ey hx hy := by
    obtain ⟨z,hz,rfl⟩ := lift _ ex hx
    obtain ⟨w,hw,rfl⟩ := lift _ ey hy
    apply ((h.links z w hz hw (hx.map a b e rfl)
      (hy.map a b e rfl)).map a.continuous_pt.continuousOn).mono
    rintro _ ⟨u,⟨hu,mu⟩,rfl⟩
    exact ⟨(critical_map_iff a b e rfl (d u)).mp hu,
      by rw [← Scheme.pt.pt_comp, e, Scheme.pt.pt_comp]; exact mu⟩

private lemma Linked.of_pb
    {p : Y ⟶ W} {a : Y ⟶ X} {b : W ⟶ V'} (sq : IsPullback a p f b)
    {s : W.pt ℂ} (h : Linked p (a.rawMap g) (b.pt ⁻¹' U) s) :
    Linked f g U (b.pt s) :=
  .of_map a b sq.w (fun _ ↦ (bijective_dPt_of_isPullback sq _).2) s
    (fun _ e _ ↦ ⟨sq.ptLift _ _ e, sq.ptLift_snd .., sq.ptLift_fst ..⟩) h

private lemma Linked.of_open
    (a : Y ⟶ X) [IsOpenImmersion a]
    (lift : ∀ x : X.pt ℂ, f.Critical x g → x ∈ Set.range a.pt)
    {s : V'.pt ℂ} (h : Linked (a ≫ f) (a.rawMap g) U s) :
    Linked f g U s := by
  rw [← Scheme.pt.pt_id s]
  refine Linked.of_map a (𝟙 _) (p := a ≫ f) (Category.comp_id _).symm
    (fun _ ↦ ((a.etaleAt _).bijective_relD rfl rfl).2) s ?_ ?_
  · intro x ex hx
    obtain ⟨y,rfl⟩ := lift _ hx
    exact ⟨y, by rw [Scheme.pt.pt_comp, ex, Scheme.pt.pt_id], rfl⟩
  · rwa [show (Scheme.Hom.pt (𝟙 V') : _ → V'.pt ℂ) = id from funext Scheme.pt.pt_id, Set.preimage_id]

end

section

open Analytic

private lemma joinedIn_open [Connectivity] {X : SchFT ℂ}
    [Smooth X.π] [PreirreducibleSpace X.X]
    (U : X.X.Opens) (x y : X.ratPt)
    (hx : x.val.support ∈ U) (hy : y.val.support ∈ U) :
    JoinedIn {z : X.ratPt | z.val.support ∈ U} x y := by
  let Y := X.openSub U
  let i : Y ⟶ X := X.openImm U
  obtain ⟨a,rfl⟩ := (i.mem_range_analytic_pt x).mpr ⟨⟨_,hx⟩,rfl⟩
  obtain ⟨b,rfl⟩ := (i.mem_range_analytic_pt y).mpr ⟨⟨_,hy⟩,rfl⟩
  have : Smooth Y.π := by rw [← i.over]; infer_instance
  have : PreirreducibleSpace Y.X := i.hom.isOpenEmbedding.preirreducibleSpace
  have := (Connectivity.preconn_iff Y (Sp.pt (.id ℂ))).mpr inferInstance
  have : ConnectedSpace Y.ratPt := ⟨⟨a⟩⟩
  have := CManifold.lpc Y.ratPt
  have : PathConnectedSpace Y.ratPt := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined a b
  refine ⟨γ.map (i.continuous_pt _), fun t ↦ ?_⟩
  exact (γ t).val.support.property

variable {σ : Type} [Fintype σ] {Y : SchFT ℂ}

private lemma decomposes (s : (Params σ ℂ).ratPt)
    (x : (Y.prod (Params σ ℂ)).X.pt ℂ) (e : (Y.snd _).hom.pt x = s.val) :
    ∃ a : Y.ratPt, x = (pairPt a s).val := by
  have hx := (Y.snd _).pt_over x
  rw [e, s.property] at hx
  let t : (Y.prod (Params σ ℂ)).ratPt := ⟨x,hx.symm⟩
  have ht : t = pairPt ((Y.fst _).pt t) s :=
    prod_pt_ext (fst_pairPt ..).symm (by rw [snd_pairPt]; exact Subtype.ext e)
  exact ⟨_, congrArg Subtype.val ht⟩

private lemma linked_total [Connectivity] [Smooth Y.π] [PreirreducibleSpace Y.X]
    (R : Perturbation σ Y) (hr : Y.Renders R.h)
    (U : Set ((Params σ ℂ).X.pt ℂ)) (W : (Params σ ℂ).X.Opens)
    (mem : ∀ z, z.support ∈ W → z ∈ U)
    (s : (Params σ ℂ).ratPt) (ws : s.val.support ∈ W)
    (sm : Y.SimpleMorse (R.fiber (Params.coord s))) :
    Linked (Y.snd _).hom R.total U s.val where
  mem := mem _ ws
  morse x ex cx := by
    obtain ⟨a,rfl⟩ := decomposes s x ex
    have h := R.pair_fiber a s
    exact h.2.2.mpr (sm.morse _ (h.2.1.mp cx))
  inj x y ex ey cx cy e := by
    obtain ⟨a,rfl⟩ := decomposes s x ex
    obtain ⟨b,rfl⟩ := decomposes s y ey
    rw [sm.inj a b ((R.pair_fiber a s).2.1.mp cx) ((R.pair_fiber b s).2.1.mp cy)
      (by rwa [← (R.pair_fiber a s).1, ← (R.pair_fiber b s).1])]
  links x y ex ey cx cy := by
    obtain ⟨M⟩ := R.exists_model
    have := M.smooth hr
    have := M.preirreducibleSpace hr
    let j (z : M.C.ratPt) := M.i.hom.pt z.val
    let op := M.f.hom ⁻¹ᵁ W
    have lift x (e : (Y.snd _).hom.pt x = s.val) (c : (Y.snd _).hom.Critical x R.total) :
        ∃ z : M.C.ratPt, j z = x ∧ z.val.support ∈ op := by
      obtain ⟨z,rfl⟩ := (M.crit.critical_iff _).mp c
      rw [← Scheme.pt.pt_comp, ← comp_hom] at e
      have hz := M.f.pt_over z
      change M.f.hom.pt z = _ at e
      rw [e, s.property] at hz
      refine ⟨⟨z,hz.symm⟩,rfl,?_⟩
      change M.f.hom z.support ∈ W
      rwa [← support_pt, e]
    obtain ⟨a,rfl,ha⟩ := lift x ex cx
    obtain ⟨b,rfl,hb⟩ := lift y ey cy
    apply ((joinedIn_open op a b ha hb).map (f := j)
      (M.i.hom.continuous_pt.comp continuous_subtype_val).continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨M.crit.critical _, mem _ hz⟩

variable {F : Farm}

private lemma ac_connected [Connectivity] (F : Farm) : ConnectedSpace (AC F).X := by
  let e : (AC F).ratPt ≃ₜ F.A.pt ratCx :=
    (F.A.cart _).pb.anHomeomorph (Subsingleton.elim ..)
  exact (Connectivity.conn_iff (AC F) _).mp
    (e.symm.surjective.connectedSpace e.symm.continuous)

private lemma exists_linked [Connectivity] (A : Trial F σ)
    (U : Set ((V σ).pt ℂ))
    (d : MvPolynomial σ ℚ) (hd : d ≠ 0)
    (hu : ∀ z, z.toRingHom d ≠ 0 → z ∈ U) :
    ∃ s, Linked A.v A.t U s := by
  have : Smooth F.A.π := by rw [← (F.X.openImm F.U).over]; infer_instance
  have : Smooth (AC F).π := MorphismProperty.of_isPullback (F.A.cart _).pb inferInstance
  have := ac_connected F
  have := (AC F).π.isIntegral_of_smooth
  obtain ⟨Ω,hΩ,h⟩ := A.toSeed.perturbation.simple_morse
    A.toSeed.renders_perturbation (by norm_num)
  let k := algebraMap ℚ ℂ
  have dne : MvPolynomial.map k d ≠ 0 :=
    (MvPolynomial.map_injective k k.injective).ne hd |>.trans_eq (map_zero _)
  have : Nonempty (Params σ ℂ).X := inferInstanceAs (Nonempty (PrimeSpectrum _))
  obtain ⟨s,hs,sd⟩ := Params.exists_ratPt_mem_avoid hΩ.nonempty dne
  obtain ⟨j,sq,e⟩ := A.complexGraph
  refine ⟨_, Linked.of_open A.i.hom (fun _ ↦ A.critical_range)
    (Linked.of_pb sq (s := s.val) ?_)⟩
  rw [e]
  let W : (Params σ ℂ).X.Opens := PrimeSpectrum.basicOpen (MvPolynomial.map k d)
  refine linked_total _ A.toSeed.renders_perturbation _ W ?_ s
    ((Params.mem_basicOpen ..).mpr sd) (h s hs)
  intro z hz
  refine hu _ ?_
  rw [Params.cart_hom, Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply,
    ← Sp.eval_raw, eval_ne_zero_iff, Sp.raw_unit_iff]
  exact hz

end

/-! ## Complex parameters -/

variable {σ : Type}

namespace V

def subst (s : σ → ℂ) : MvPolynomial σ ℚ →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) s

lemma continuous_subst (d : MvPolynomial σ ℚ) : Continuous (fun s ↦ subst s d) := by
  induction d using MvPolynomial.induction_on with
  | C => simp only [subst,MvPolynomial.eval₂Hom_C]; exact continuous_const
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh
  | mul_X _ j ih =>
    simp only [map_mul, subst, MvPolynomial.eval₂Hom_X']
    exact ih.mul (continuous_apply _)

def coordinates (σ : Type) : (V σ).pt ℂ ≃ₜ (σ → ℂ) where
  toFun z j := z.toRingHom (MvPolynomial.X j)
  invFun w := Sp.pt (subst w)
  left_inv z := by
    refine (congrArg Sp.pt ?_).trans (Sp.pt_toRingHom z)
    ext j <;> simp [subst]
  right_inv w := by
    ext j
    simp [subst]
  continuous_toFun := continuous_pi fun _ ↦ Sp.continuous_toRingHom_apply ..
  continuous_invFun := Sp.continuous_pt continuous_subst

lemma subst_coordinates (z : (V σ).pt ℂ) :
    subst (coordinates σ z) = z.toRingHom :=
  (Sp.toRingHom_pt _).symm.trans (congrArg Scheme.pt.toRingHom ((coordinates σ).left_inv z))

end V

open Polynomial

namespace P

def subst (w : (σ → ℂ) × ℂ) : Poly σ →+* ℂ :=
  eval₂RingHom (V.subst w.1) w.2

lemma continuous_subst (q : Poly σ) :
    Continuous (fun w ↦ subst w q) := by
  induction q using Polynomial.induction_on with
  | C d =>
    simp only [subst, coe_eval₂RingHom, eval₂_C]
    exact (V.continuous_subst d).comp continuous_fst
  | add _ _ ih jh => simp only [map_add]; exact ih.add jh
  | monomial n a ih =>
    simp only [pow_succ, ← mul_assoc, map_mul]
    simp only [map_mul] at ih
    refine ih.mul ?_
    simp [subst]
    exact continuous_snd

def coordinates (σ : Type) : (P σ).pt ℂ ≃ₜ ((σ → ℂ) × ℂ) where
  toFun z := (V.coordinates σ ((v σ).pt z), z.toRingHom X)
  invFun w := Sp.pt (subst w)
  left_inv z := by
    refine (congrArg Sp.pt ?_).trans (Sp.pt_toRingHom z)
    dsimp only
    rw [subst,V.subst_coordinates,v,Sp.map_pt,Sp.toRingHom_pt]
    exact Polynomial.ringHom_ext (fun p ↦ by simp) (by simp)
  right_inv w := by
    dsimp only
    refine Prod.ext ?_ ?_
    · funext j
      change ((v σ).pt _).toRingHom (MvPolynomial.X j) = _
      simp [v,subst,V.subst]
    · simp [subst]
  continuous_toFun := ((V.coordinates _).continuous.comp (v σ).continuous_pt).prodMk
    (Sp.continuous_toRingHom_apply _ _)
  continuous_invFun := Sp.continuous_pt continuous_subst

lemma subst_coordinates (z : (P σ).pt ℂ) :
    subst (coordinates σ z) = z.toRingHom :=
  (Sp.toRingHom_pt _).symm.trans (congrArg Scheme.pt.toRingHom ((coordinates σ).left_inv z))

lemma coordinates_fst (z : (P σ).pt ℂ) :
    (coordinates σ z).1 = V.coordinates σ ((v σ).pt z) := rfl

lemma coordinates_s (z : (P σ).pt ℂ) (j : σ) :
    (coordinates σ z).1 j = z.eval (s j) := by
  rw [coordinates_fst, s, ← eval_pt, V.s, Sp.eval_raw]
  rfl

lemma coordinates_t (z : (P σ).pt ℂ) :
    (coordinates σ z).2 = z.eval (t σ) := by rw [t, Sp.eval_raw]; rfl

private lemma join (q : Poly σ) (x y : (σ → ℂ) × ℂ)
    (hx : subst x q ≠ 0) (hy : subst y q ≠ 0) :
    JoinedIn {z | subst z q ≠ 0} x y := by
  let L (x y : ℂ) : ℂ[X] := C x + Polynomial.X * (C y - C x)
  let z (w : ℂ) := ((fun j ↦ x.1 j + w * (y.1 j - x.1 j)), x.2 + w * (y.2 - x.2))
  have cont : Continuous z := by unfold z; fun_prop
  let v := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ[X]) (fun j ↦ L (x.1 j) (y.1 j))
  let p := eval₂RingHom v (L x.2 y.2)
  have spec (w) : (evalRingHom w).comp p = subst (z w) := by
    ext <;> simp [p,v,L,z,subst,V.subst]
  have eval (w) : (p q).eval w = subst (z w) q := RingHom.congr_fun (spec w) q
  have z₀ : z 0 = x := by simp [z]
  have z₁ : z 1 = y := by simp [z]
  have h₀ : (p q).eval 0 ≠ 0 := by rwa [eval,z₀]
  have h₁ : (p q).eval 1 ≠ 0 := by rwa [eval,z₁]
  have ne : p q ≠ 0 := by intro h; rw [h] at h₀; simp at h₀
  have conn := (finite_setOfPred_isRoot ne).countable.isPathConnected_compl_of_one_lt_rank
    (by simp)
  rw [← z₀, ← z₁]
  exact ((conn.joinedIn 0 h₀ 1 h₁).map cont.continuousOn).mono (by
    rintro _ ⟨w,hw,rfl⟩
    change subst (z w) q ≠ 0
    rw [← eval]
    exact hw)

end P

namespace Trial

private def absolute (X : SchFT ℚ) : X.pt ratCx ≃ₜ X.X.pt ℂ where
  toFun := Subtype.val
  invFun x := ⟨x,Subsingleton.elim ..⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id'.subtype_mk _

variable [Fintype σ] {F : Farm} (A : Trial F σ)

def map : C(A.S.pt ratCx, (σ → ℂ) × ℂ) :=
  ⟨fun x ↦ P.coordinates σ (A.f.pt x.val),
    (P.coordinates σ).continuous.comp (A.f.continuous_pt.comp continuous_subtype_val)⟩

lemma map_eq (x : A.S.pt ratCx) :
    A.map x = (V.coordinates σ (A.v.pt x.val), x.val.eval A.t) := by
  refine Prod.ext ?_ (P.coordinates_t _ |>.trans (eval_pt ..))
  rw [v, Scheme.pt.pt_comp]; rfl

def good : Set ((σ → ℂ) × ℂ) := {w | P.subst w A.q ≠ 0}

lemma mem_good (z : (P σ).pt ℂ) :
    P.coordinates σ z ∈ A.good ↔ IsUnit (Sp.raw A.q z.support) := by
  rw [good, Set.mem_ofPred, P.subst_coordinates, ← Sp.eval_raw, z.eval_ne_zero_iff]

lemma open_good : IsOpen A.good :=
  isOpen_ne_fun (P.continuous_subst _) continuous_const

lemma goodAdmits (x : A.S.pt ratCx) (hx : A.map x ∈ A.good) :
    A.GoodAt x.val.support :=
  A.goodAt_q _ (by rw [← support_pt, ← A.mem_good]; exact hx)

open Analytic Pencil

lemma exists_pencil [Connectivity] :
    ∃ s nodes, IsPencil F.d A.map A.good s nodes := by
  obtain ⟨d,hd,tube⟩ := tube_of_polynomial A.good V.subst V.continuous_subst A.q A.q_ne
    (fun _ _ h ↦ by_contra h)
  obtain ⟨s,h⟩ := exists_linked A
    {z | V.subst (V.coordinates σ z) d ≠ 0} d hd
    (by simp [V.subst_coordinates])
  refine ⟨V.coordinates σ s, criterion (π := A.v) A.map.continuous (absolute A.S)
    (V.coordinates σ) (V.coordinates σ).injective A.t (fun x ↦ A.map_eq x)
    inferInstance A.dim_v A.reg_t tube s h.mem ?_ h.morse h.inj h.links⟩
  intro x hx ex
  let z : A.S.pt ratCx := ⟨x,Subsingleton.elim ..⟩
  exact (A.crit_iff x).mp hx (A.goodAdmits z (by rw [A.map_eq]; exact ex)).1.smoothAt

lemma path_good [Connectivity] : IsPathConnected A.good := by
  obtain ⟨s,n,h⟩ := A.exists_pencil
  obtain ⟨z,hz⟩ := h.cofinite.exists_notMem
  have hx : (s,z) ∈ A.good := not_not.mp hz
  exact ⟨_,hx,fun y hy ↦ P.join _ _ y hx hy⟩

open TameFamily

private lemma absolute_prod {X Y Z : Scheme.{0}} {f : X ⟶ Sp ℚ} {g : Y ⟶ Sp ℚ}
    {a : Z ⟶ X} {b : Z ⟶ Y} (sq : IsPullback a b f g) :
    IsHomeomorph (fun z : Z.pt ℂ ↦ (a.pt z, b.pt z)) := by
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨sq.isEmbedding_pt,?_⟩
  rintro ⟨x,y⟩
  exact ⟨sq.ptLift x y (Subsingleton.elim ..), Prod.ext (sq.ptLift_fst ..) (sq.ptLift_snd ..)⟩

lemma trivial (U : F.X.X.Opens) (hu : U ≤ F.U) :
    TrivialOver A.projection A.map U := by
  have h := ((absolute (F.X.openSub U)).symm.prodCongr (V.coordinates σ)).isHomeomorph.comp
    ((absolute_prod (A.isPullback_open U hu)).comp (absolute _).isHomeomorph)
  unfold TrivialOver
  convert h using 1
  ext x
  · rfl
  · simp only [A.map_eq, Function.comp_apply, Scheme.pt.pt_comp]
    rfl

lemma path_total : PathConnectedSpace (A.S.pt ratCx) := by
  have : ConnectedSpace (A.G.pt ratCx) := by
    have h := A.trivial _ le_rfl
    unfold TrivialOver at h
    exact (h.homeomorph _).symm.surjective.connectedSpace (h.homeomorph _).symm.continuous
  apply pathConnectedSpace_pt_of_snc A.snc_total A.i
  intro x hx
  simp only [Scheme.IdealSheafData.support_comap] at hx
  exact A.range_i x ((F.memU _).mpr fun j _ ↦ hx j)

open Betti

lemma copen_iff (x : A.S.pt ratCx) (U : F.X.X.Opens) :
    x ∈ copen (A.projection.hom ⁻¹ᵁ U) ↔ A.p x.val.support ∈ U := by
  rw [copen, Hom.mem_range_analytic_pt]
  exact ⟨by rintro ⟨y, e⟩; rw [← e]; exact y.property, fun hx ↦ ⟨⟨_,hx⟩,rfl⟩⟩

lemma move [AnalyticMoves] (x : A.S.pt ratCx) (hx : A.GoodAt x.val.support)
    (U : F.X.X.Opens) (B : (Fin F.n → Prop) → Prop)
    (hu : ∀ z, z ∈ U ↔ B (fun j ↦ z ∈ (F.D j).support)) :
    CanMove A.map (copen (A.projection.hom ⁻¹ᵁ U)) x := by
  have e : copen (A.projection.hom ⁻¹ᵁ U) =
      Subtype.val ⁻¹' {y | B (fun j ↦ y.support ∈ ((F.D j).comap A.p).support)} := by
    ext
    simp only [copen_iff, hu, Set.mem_preimage, Set.mem_ofPred,
      Scheme.IdealSheafData.support_comap]
    rfl
  rw [e]
  refine CanMove.pullback (hx.1.canMove (x := x.val) B)
    (P.coordinates σ).symm.continuous
    (fun _ ↦ ((P.coordinates σ).symm_apply_apply _).symm)
    (.of_comp (continuous_subtype_val.prodMk A.map.continuous)
      continuous_fst Topology.IsEmbedding.subtypeVal)
    (fun y w he ↦ ⟨⟨y,Subsingleton.elim ..⟩,rfl,?_⟩)
  change P.coordinates σ (A.f.pt y) = w
  rw [he, Homeomorph.apply_symm_apply]

lemma proper_map : IsProperMap A.map :=
  (P.coordinates σ).isProperMap.comp
    (A.f.isProperMap_pt.comp (absolute A.S).isProperMap)

/-- A trial supplies all tame-family data. -/
def family [Connectivity] [AnalyticMoves] : TameFamily F where
  S := A.S
  p := A.projection
  σ := σ
  f := A.map
  good := A.good
  s := A.exists_pencil.choose
  nodes := A.exists_pencil.choose_spec.choose
  proper := A.proper_map
  open_good := A.open_good
  path_good := A.path_good
  smooth := A.smooth_total
  path_S := A.path_total
  trivial := A.trivial
  move_boundary x hx :=
    A.move x (A.goodAt_boundary _ (mt (A.copen_iff x F.U).mpr hx))
      F.U (fun p ↦ ∀ j ∈ F.isB, ¬ p j) F.memU
  move_good x hx :=
    A.move x (A.goodAdmits x hx) F.W (fun p ↦ ∀ j, ¬ p j) F.memW
  pencil := A.exists_pencil.choose_spec.choose_spec
  algebraic :=
    ⟨⟨_,P.π σ⟩,⟨_,V.π σ⟩,A.f,P.v σ,(P.coordinates σ).toEquiv,(V.coordinates σ).toEquiv,
      inferInstanceAs (IsAffine (P σ)), inferInstanceAs (IsAffine (V σ)),
      A.equation.closed,inferInstanceAs (Smooth A.v),fun _ ↦ rfl,P.coordinates_fst,
      fun x h ↦ (A.goodAdmits x h).1.smoothAt⟩

end Trial

end OAI.NumberTheory.Transcendence.MumfordTate.M.Cultivation
