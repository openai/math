module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArithKit
public import OAI.NumberTheory.Transcendence.Deep.Lisse.TopPath
public import OAI.NumberTheory.Transcendence.Deep.Artin.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageComplex
public import OAI.NumberTheory.Transcendence.Curves.Cover.RET
import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-!
# The archimedean paths

The natural map from complex to arithmetic paths.
On a punctured line over ℚ, loops are dense in the kernel of the map
to Galois. We deduce this from algebraicity of clopens.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

open Curves EtSite Site

theorem Geom.sendPath_heq {R S : Site} {f g : Geom R S}
    (e : f = g) {x y} (p : R.FPath x y) : f.sendPath p ≍ g.sendPath p := by subst g; rfl

namespace Arch

variable [EtaleAnFacts] {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
  {X Y : Scheme.{0}} {x y : T}

/-- Étale path induced by an ordinary path. -/
def path (f : C(T, X.pt ℂ)) (p : πpath x y) :
    EtPath (via f x) (via f y) :=
  (via f).sendPath (TopSite.finitePath p)

@[simp]
theorem path_refl (f : C(T, X.pt ℂ)) : path f (.refl x) = .refl _ := by simp [path]

@[simp]
theorem path_trans {z : T} (f : C(T, X.pt ℂ)) (p : πpath x y) (q : πpath y z) :
    path f (p.trans q) = (path f p).trans (path f q) := by
  simp [path, TopSite.finitePath_trans, Geom.sendPath_trans]

@[simp]
theorem path_symm (f : C(T, X.pt ℂ)) (p : πpath x y) :
    path f p.symm = (path f p).symm := by simp [path, Geom.sendPath_symm]

theorem path_tr (f : C(T, X.pt ℂ)) (p : πpath x y)
    {A : (EtSite X).pt → Type*} {a : Sheets A} (ha : a.Lisse) :
    (path f p).tr ha = (ha.pull (via f)).isLocal.tr p := by
  rw [path, Geom.sendPath_tr, TopSite.finitePath_tr]

theorem path_map (g : C(T, U)) (f : C(U, X.pt ℂ)) (p : πpath x y) :
    path f (p.map g) = path (f.comp g) p := by
  rw [path, ← TopSite.send_finitePath, ← Geom.sendPath_comp]
  exact eq_of_heq (Geom.sendPath_heq (via_pre f g) _)

theorem sendPath_path (f : C(T, X.pt ℂ)) (p : πpath x y) (g : X ⟶ Y) :
    (EtSite.map g).sendPath (path f p) = path ⟨_, g.continuous_pt.comp f.continuous⟩ p := by
  rw [path, ← Geom.sendPath_comp]
  exact eq_of_heq (Geom.sendPath_heq (via_post f g) _)

theorem path_rat_aux {x y : (Sp ℚ).pt ℂ} (p : πpath x y) :
    path (ContinuousMap.id _) p = (EtEmbedding.rat (.id ℂ)).path := by
  have : Subsingleton ((Sp ℚ).pt ℂ) := ⟨fun a b => by
    rw [← Sp.pt_toRingHom a, ← Sp.pt_toRingHom b, Subsingleton.elim a.toRingHom b.toRingHom]⟩
  have e : x = y := Subsingleton.elim ..
  subst y
  have ep : p = .refl x := by
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    rw [show γ = .refl x from Path.ext (funext fun _ => Subsingleton.elim ..)]
    rfl
  rw [ep, path_refl]
  exact EtEmbedding.id_path.symm

theorem path_rat (f : C(T, (Sp ℚ).pt ℂ)) (p : πpath x y) :
    path f p = (EtEmbedding.rat (.id ℂ)).path :=
  (path_map f (ContinuousMap.id _) p).symm.trans (path_rat_aux _)

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A]

theorem global_sol (f : C(T, (Sp R).pt ℂ)) (s : ∀ x, Sol (via f x).rv A)
    (hc : ∀ a : A, Continuous (fun x => (s x a : ℂ))) :
    ((via f).pullSheets (sol R A)).Global s := by
  have hu : ((via f).over (affine R A)).Global
      (fun x => (via f x).liftSol.symm (s x)) :=
    fun U => via_good.mpr (Sp.continuous_pt_iff.mpr hc |>.comp continuous_subtype_val)
  intro U
  exact ((via f).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..

theorem path_trSol [ConnectedSpace (PrimeSpectrum R)] [Module.Finite R A]
    (f : C(T, (Sp R).pt ℂ)) (p : πpath x y) (s : ∀ x, Sol (via f x).rv A)
    (hc : ∀ a : A, Continuous (fun x => (s x a : ℂ))) :
    (path f p).trSol (s x) = s y := by
  rw [FPath.trSol, path_tr]
  exact Sheets.IsLocal.tr_global _ (global_sol f s hc) p

end Arch

namespace MeasureET.ArithKit

open MumfordTate.L

variable (B : Base)

abbrev planeMap : C(B.plane, (Sp B.line.R).pt ℂ) := ⟨_, B.line.basePlane.continuous⟩

abbrev cx (x : B.plane) : TracePt B.line where
  Ω := ℂ
  x := x
  ok := (B.line.basePlane_unit x).ne_zero

theorem cx_anchor : cx B B.anchor = baseC B := rfl

variable [EtaleAnFacts]

abbrev an := Arch.via (planeMap B)

attribute [local implicit_reducible] Line.basePlane TracePt.evHom Sp.pt

theorem cx_geo (x : B.plane) : (cx B x).geo = an B x := rfl

variable {x y : B.plane}

abbrev anPath (p : πpath x y) : EtPath (cx B x).geo (cx B y).geo :=
  Arch.path (planeMap B) p

def walk (p : πpath B.anchor x) : Arrow B (cx B x) :=
  (startC B).trans (anPath B (x := B.anchor) (y := x) p)

/-- Monodromy from anchor loops. -/
def arch (p : B.Loop) : Γ B := (walk B p).trans (startC B).symm

theorem arch_startC (p : B.Loop) : (arch B p).trans (startC B) = walk B p := by
  simp [arch, FPath.trans_assoc]

theorem inc_walk (p : πpath B.anchor x) :
    inc (d B) (walk B p) = algebraMap qbar ℂ := by
  let i := (kit B).complex.embedding.push (d B)
  let j : EtEmbedding (EtSite.map (d B) (cx B B.anchor).geo)
      (EtSite.map (d B) (cx B x).geo) := EtEmbedding.rat (.id ℂ)
  refine inc_eq (d B) (walk B p) (j.comp i) ?_
  rw [walk, anPath, Geom.sendPath_trans, startC_path, EtEmbedding.sendPath_path,
    Arch.sendPath_path, Arch.path_rat, EtEmbedding.comp_path]
  rfl

@[simp]
theorem walk_refl : walk B (.refl _) = startC B := by
  rw [walk, anPath, Arch.path_refl]
  exact FPath.trans_refl (startC B)

theorem inc_startC : inc (d B) (startC B) = algebraMap qbar ℂ := by
  have e := inc_walk B (.refl _)
  rwa [walk_refl] at e

theorem gal_arch (p : B.Loop) : gal B (arch B p) = 1 := by
  ext z : 1
  rw [gal, gal_apply]
  apply (algebraMap qbar ℂ).injective
  have := inc_walk B p
  rw [← arch_startC, inc_trans, inc_startC] at this
  exact DFunLike.congr_fun this z

theorem arch_refl : arch B (.refl _) = 1 := by simp [arch]; rfl

theorem arch_trans (p q : B.Loop) : arch B (p.trans q) = arch B q * arch B p := by
  change _ = (arch B p).trans (arch B q)
  simp [arch,walk,anPath,FPath.trans_assoc]

theorem arch_symm (p : B.Loop) : arch B p.symm = (arch B p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← arch_trans]; simp [arch_refl])

/-- Monodromy subgroup. -/
def mon : Subgroup (Γ B) where
  carrier := Set.range (arch B)
  one_mem' := ⟨_, arch_refl B⟩
  mul_mem' := by rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, arch_trans ..⟩
  inv_mem' := by rintro _ ⟨_, rfl⟩; exact ⟨_, arch_symm ..⟩

theorem tr_along (A : Cover B.line) (p : Path x y) (s : B.Fiber A x) (t : B.Fiber A y)
    (h : B.Along A p s t) :
    (anPath B (.mk p)).trSol (((cx B x).fiber A).symm s) = ((cx B y).fiber A).symm t := by
  let g : C(A.Pt (algebraMap ℚ ℂ), B.plane) := ⟨_, A.continuous_proj _⟩
  obtain ⟨s,hs⟩ := s
  obtain ⟨t,ht⟩ := t
  obtain rfl : x = g s := Subtype.ext hs.symm
  obtain rfl : y = g t := Subtype.ext ht.symm
  obtain ⟨q,hq⟩ := h
  have : (Path.Homotopic.Quotient.mk q).map g = .mk p :=
    congrArg Path.Homotopic.Quotient.mk (show q.map g.continuous = p from
      Path.ext (funext fun t => Subtype.ext (hq t)))
  rw [← this, anPath, Arch.path_map]
  exact Arch.path_trSol ((planeMap B).comp g) (.mk q)
    (fun r => ((cx B (g r)).fiber A).symm ⟨r,rfl⟩) (fun a => Sol.continuous_apply _)

variable {B} {I : Type} {act : Γ B →* Equiv.Perm I} {A : Cover B.line}

theorem Model.along (m : Model B act A) {x : B.plane} (p : Path B.anchor x)
    (i : I) (t : B.Fiber A x) (h : B.Along A p (m.sheet i) t) :
    m.atPath (walk B (.mk p)) i = t := by
  change (cx B x).fiber A ((walk B _).trSol _) = t
  rw [walk, FPath.trSol_trans, Equiv.trans_apply, ← Equiv.eq_symm_apply]
  have := tr_along B A p _ _ h
  change (anPath B _).trSol (((cx B _).fiber A).symm ((cx B _).fiber A _)) = _ at this
  rwa [Equiv.symm_apply_apply] at this

theorem Model.mon (m : Model B act A) (p : Path B.anchor B.anchor)
    (i j : I) (h : B.Along A p (m.sheet i) (m.sheet j)) :
    j = act (arch B (.mk p)) i := by
  have e := m.along p i _ h
  rw [← arch_startC, m.atPath_pre] at e
  exact m.sheet.injective e.symm

end MeasureET.ArithKit

/- For density we want all points in a finite fiber related by a
gal-trivial loop to be joined by an archimedean path in the cover.
Indeed the clopen path component gives an algebraic idempotent over
qbar. Its values must agree at the two points, as we now show
(by finite descent of the coefficients). -/

section Idempotent

open TensorProduct MeasureET
open Algebra.TensorProduct (includeLeft includeRight)

variable {R A : Type} [CommRing R] [Algebra ℚ R] [ConnectedSpace (PrimeSpectrum R)]
  [CommRing A] [Algebra R A] [Module.Finite R A] [Algebra.Etale R A]
  {x : (EtSite (Sp R)).pt} [CharZero x.Ω] [IsAlgClosure ℚ x.Ω]
  {g : EtPath x x}
  (h : EtSite.gal (Sp.map (algebraMap ℚ R)) g = 1)
include h

namespace EtSite

theorem trSol_abs (s : Sol x.rv A)
    {K : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K] [Algebra.Etale ℚ K]
    (f : Sol ((algebraMap R A).comp (algebraMap ℚ R)) K) (b : K) :
    g.trSol s (f b) = s (f b) := by
  rw [← res_apply, ← g.trSol_res]
  unfold spMap
  rw [inc_trSol, ← gal_apply, h]
  rfl

open Polynomial

/-- Values on an idempotent are invariant. -/
theorem trSol_idem (s : Sol x.rv A) (a : A) (ha : IsIdempotentElem a) :
    g.trSol s a = s a := by
  /- a comes from finite étale ℚ[X]/(X²-X) -/

  let p : ℚ[X] := X ^ 2 - X
  let i := (algebraMap R A).comp (algebraMap ℚ R)
  have e : p.eval₂ i a = 0 := by simp [p, sq, ha.eq]
  let f : Sol i (AdjoinRoot p) := ⟨AdjoinRoot.lift _ _ e, fun _ => AdjoinRoot.lift_of ..⟩
  have hp : p.Monic := monic_X_pow_sub (by rw [degree_X]; decide)
  have : Algebra.Etale ℚ (AdjoinRoot p) := EtRoot.etale_adjoinRoot _ hp
    ⟨-4, derivative p, by simp [p]; ring⟩
  have : Module.Finite ℚ (AdjoinRoot p) := .of_basis (AdjoinRoot.powerBasis' hp).basis
  rw [← show f (AdjoinRoot.root p) = a from AdjoinRoot.lift_root (h := e) ..]
  exact trSol_abs h s f _

variable [Algebra ℚ A]
  {K : Type} [Field K] [CharZero K]

theorem trSol_tensor_idem_finite [FiniteDimensional ℚ K]
    (s : Sol x.rv A) (e e' : A ⊗[ℚ] K →+* x.Ω)
    (he : ∀ a, e (a ⊗ₜ 1) = s a)
    (he' : ∀ a, e' (a ⊗ₜ 1) = g.trSol s a)
    (eq : ∀ b, e (1 ⊗ₜ b) = e' (1 ⊗ₜ b))
    (c) (hc : IsIdempotentElem c) : e' c = e c := by
  have : Algebra.Etale ℚ K :=
    .mk ((Algebra.FormallyEtale.iff_isSeparable ..).mpr inferInstance)
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  have : Algebra.Etale R (A ⊗[ℚ] K) := .comp _ A _
  have : Module.Finite R (A ⊗[ℚ] K) := .trans A _
  let t : Sol x.rv (A ⊗[ℚ] K) := ⟨e, fun r => (he _).trans (s.commutes r)⟩
  have hts : t.comp includeLeft = s := Sol.ext he
  have hts' : (g.trSol t).comp includeLeft = g.trSol s := by rw [← g.trSol_comp, hts]
  have hex : ∀ u, e' u = g.trSol t u := by
    have ha (a) : e' (a ⊗ₜ 1) = g.trSol t (a ⊗ₜ 1) := (he' a).trans (DFunLike.congr_fun hts'.symm a)
    have hb (b) : e' (1 ⊗ₜ b) = g.trSol t (1 ⊗ₜ b) := by
      rw [← eq]
      exact (trSol_abs h t ((Sol.equivAlgHom.symm includeRight).ofEq (Subsingleton.elim ..)) b).symm
    intro u
    induction u using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul a b =>
      rw [show a ⊗ₜ[ℚ] b = (a ⊗ₜ[ℚ] 1) * (1 ⊗ₜ b) by simp, map_mul, map_mul, ha, hb]
  exact (hex c).trans (trSol_idem h t _ hc)

theorem trSol_tensor_idem' [Algebra.IsAlgebraic ℚ K]
    (s : Sol x.rv A) (e e' : A ⊗[ℚ] K →+* x.Ω)
    (he : ∀ a, e (a ⊗ₜ 1) = s a)
    (he' : ∀ a, e' (a ⊗ₜ 1) = g.trSol s a)
    (eq : ∀ b, e (1 ⊗ₜ b) = e' (1 ⊗ₜ b))
    (c) (hc : IsIdempotentElem c) : e' c = e c := by
  obtain ⟨S,rfl⟩ := TensorProduct.exists_finset c
  let V := Set.range (fun i : S => i.val.2)
  let F := IntermediateField.adjoin ℚ V
  have : Finite V := Set.finite_range _ |>.to_subtype
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let φ := Algebra.TensorProduct.map (AlgHom.id ℚ A) F.val
  have hi : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap F.val.toLinearMap F.val.injective
  obtain ⟨b,hb⟩ : ∑ i ∈ S, i.1 ⊗ₜ i.2 ∈ φ.range := sum_mem fun i hi' =>
    ⟨i.1 ⊗ₜ (⟨i.2, IntermediateField.subset_adjoin ℚ V ⟨⟨_, hi'⟩,rfl⟩⟩ : F), by simp [φ]⟩
  rw [← hb] at hc ⊢

  exact trSol_tensor_idem_finite h s (e.comp φ.toRingHom) (e'.comp φ.toRingHom)
    (by simp [φ,he]) (by simp [φ,he']) (by simp [φ,eq]) b
    (hi (by rw [map_mul]; exact hc))

theorem trSol_tensor_idem [Algebra.IsAlgebraic ℚ K]
    (s : Sol x.rv A) (e e' : K ⊗[ℚ] A →+* x.Ω)
    (he : ∀ a, e (1 ⊗ₜ a) = s a)
    (he' : ∀ a, e' (1 ⊗ₜ a) = g.trSol s a)
    (eq : ∀ b, e (b ⊗ₜ 1) = e' (b ⊗ₜ 1))
    (c) (hc : IsIdempotentElem c) : e' c = e c := by
  let i := Algebra.TensorProduct.comm ℚ A K
  rw [← i.apply_symm_apply c]
  exact trSol_tensor_idem' h s (e.comp i.toAlgHom.toRingHom) (e'.comp i.toAlgHom.toRingHom)
    (by simp [i,he]) (by simp [i,he']) (by simp [i,eq]) _ (hc.map _)

end EtSite
end Idempotent

namespace MeasureET.ArithKit
open TensorProduct MumfordTate.L

variable [EtaleAnFacts] {B : Base} {A : Cover B.line}

def atC : Sol (point B).rv A ≃ B.Sheet A :=
  (startC B).trSol.trans ((baseC B).fiber A)

omit [EtaleAnFacts] in
theorem atC_apply (s : Sol (point B).rv A) (a : A) :
    (atC s).val a = ((s a : qbar) : ℂ) := trSol_startC B s a

theorem joined_arch (s t : Sol (point B).rv A)
    (h : Joined (atC s).val (atC t).val) :
    ∃ p : B.Loop, (arch B p).trSol s = t := by
  obtain ⟨q⟩ := h
  let p : Path B.anchor B.anchor := (q.map (A.continuous_proj _)).cast
    (Subtype.ext (atC s).property).symm (Subtype.ext (atC t).property).symm
  have := tr_along B A p (atC s) (atC t) ⟨q, fun _ => rfl⟩
  unfold atC at this
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  refine ⟨.mk p, ?_⟩
  rw [arch, walk, FPath.trSol_trans, FPath.trSol_trans, FPath.trSol_symm, Equiv.trans_apply,
    Equiv.trans_apply, Equiv.symm_apply_eq]
  exact this

omit [EtaleAnFacts] in
theorem joined_gal [Cover.Clopen] (s : Sol (point B).rv A) (g : Γ B) (hg : gal B g = 1) :
    Joined (atC s).val (atC (g.trSol s)).val := by
  have : LocallyPathConnectedSpace (A.Pt (algebraMap ℚ ℂ)) :=
    Covering.locallyPath (A.isCoveringMap _)
  let ι := algebraMap qbar ℂ
  let f : (A.tensor qbar).Pt ι → A.Pt (algebraMap ℚ ℂ) :=
    fun z => z.restrictTensor.ofEq (Subsingleton.elim ..)
  have cont : Continuous f := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  obtain ⟨c,hc,eq⟩ := Cover.Clopen.exists_idempotent _ ι _
    ((IsClopen.pathComponent (atC s).val).preimage cont)
  let lift (t : Sol (point B).rv A) : Sol (RingHom.id qbar) (qbar ⊗[ℚ] A) :=
    Sol.extendTensor ((Sol.mk t.toRingHom
      (DFunLike.congr_fun (Subsingleton.elim (t.toRingHom.comp _) _))))
  have one (t : Sol (point B).rv A) (a) : lift t (1 ⊗ₜ a) = t a := by
    unfold lift
    rw [Sol.extendTensor_tmul, map_one, one_mul]; rfl
  let z (t : Sol (point B).rv A) : (A.tensor qbar).Pt ι := (lift t).map ι

  have iff (t : Sol (point B).rv A) : ι (lift t c) = 1 ↔ Joined (atC s).val (atC t).val := by
    have e : f (z t) = (atC t).val := by
      ext a
      rw [atC_apply]
      exact congrArg ι (one t a)
    rw [← e]
    exact eq (z t)
  have same : lift (g.trSol s) c = lift s c := trSol_tensor_idem hg s
    (lift s).toRingHom (lift _).toRingHom (one _) (one _)
    (fun b => ((lift s).commutes b).trans ((lift _).commutes b).symm) c hc
  rw [← iff, same, iff]

variable (B)

/-- Complex loops are dense in the kernel of the action on constants. -/
theorem ker_gal [Cover.Clopen] : (gal B).ker = (mon B).topologicalClosure := by
  apply le_antisymm
  · intro g hg
    apply EtSite.mem_closure (mon B)
    intro A _ _ _ _ s hs
    obtain ⟨p,e⟩ := joined_arch (B := B) (A := Cover.ofRing B.line A) s _
      (joined_gal (B := B) (A := Cover.ofRing B.line A) s g hg)
    exact e.symm.trans (hs _ ⟨p, rfl⟩)
  · apply Subgroup.topologicalClosure_minimal _ _
    · exact (isClosed_singleton.preimage (kit B).continuous_gal)
    · rintro _ ⟨p,rfl⟩; exact gal_arch B p

theorem ker_induction [Cover.Clopen] (P : Γ B → Prop)
    (hc : IsClosed {g | P g}) (ha : ∀ p, P (arch B p)) (g : Γ B)
    (hg : gal B g = 1) : P g := by
  have hk : g ∈ (gal B).ker := hg
  rw [ker_gal] at hk
  change g ∈ closure (mon B : Set (Γ B)) at hk
  exact closure_minimal (by rintro _ ⟨p,rfl⟩; exact ha p) hc hk

theorem gal_induction [Cover.Clopen] (P : Γ B → Prop)
    (hc : IsClosed {g | P g}) (g : Γ B)
    (ha : ∀ p, P (arch B p * sectionGal B (gal B g))) : P g := by
  let s := sectionGal B (gal B g)
  have e : gal B (g * s⁻¹) = 1 := by simp [s, gal_sectionGal]
  have := ker_induction B (fun k => P (k * s)) (hc.preimage (continuous_id.mul continuous_const))
    ha _ e
  rwa [inv_mul_cancel_right] at this

end MeasureET.ArithKit
end OAI.NumberTheory.Transcendence
