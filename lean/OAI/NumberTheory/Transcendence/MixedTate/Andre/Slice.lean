module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.MarkAction
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Torus
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Betti.Prism
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Stability on algebraic slices

A slice of an abelian scheme is an abelian variety over the algebraic
numbers realizing a fiber at an algebraic point, together with a marking
compatible with a given marking of that fiber. First we reduce stability
to constancy of the action on invariant tensors in slices
(`FixedVectors`). Monodromy invariance of a polarization follows
independently: one projective embedding of the family induces fiberwise
projective classes which are constant under transport.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti AGp Groups Exponential Siegel Theta

section

variable {S : SchFT qbar} {A : AGp S.X} {x y : S.pt qc}
  {n : Type}

abbrev base (S : SchFT qbar) (x : S.pt qc) : S.X.pt ℂ := x.val

lemma along [AnRegular]
    {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]
    (p : ∀ (x) (m : A.Mark (base S x) n), m.Integral → C(Z, X))
    (hp : ∀ u : Mark.Patch A (base S) n, Continuous
      (fun t : u.U × Z => p _ (u.mark t.1) (u.integral _) t.2))
    {m : A.Mark (base S x) n} {m' : A.Mark (base S y) n}
    (h : Mark.Reach (base S) m m') (i : ℤ) :
    pullH ℂ (p x m h.symm.integral) i = pullH ℂ (p y m' h.integral) i := by
  induction h with
  | refl => rfl
  | trans _ _ e f => exact e.trans f
  | patch u hc x y =>
    have := (BettiRegular.isOpen (S.bettiRegular qc) u.isOpen).slc
    have : ConnectedSpace u.U := (isConnected_iff_connectedSpace).mp ⟨⟨x,x.2⟩, hc⟩
    have : PathConnectedSpace u.U := .of_locallyPathConnectedSpace
    let γ := PathConnectedSpace.somePath x y
    have hom : (p _ (u.mark x) (u.integral _)).Homotopic (p _ (u.mark y) (u.integral _)) :=
      ⟨{ toFun := fun t => p _ (u.mark (γ t.1)) (u.integral _) t.2
         continuous_toFun := (hp u).comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
         map_zero_left z := congrArg (fun t => p _ (u.mark t) (u.integral _) z) γ.source
         map_one_left z := congrArg (fun t => p _ (u.mark t) (u.integral _) z) γ.target }⟩
    apply LinearMap.ext
    intro a
    rw [pullH_apply, pullH_apply, pull_H_homotopic hom]

def atFiber (X : SFT S.X) (x : S.pt qc) :
    C(X.pt (base S x), (X.post S.π).pt qc) where
  toFun a := ⟨a.val, by
    change (X.π ≫ S.π).pt a.val = qc
    rw [Scheme.pt.pt_comp, a.property]
    exact x.property⟩
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val

def includeFiber {X : SFT S.X} {Y : SchFT qbar}
    {u : Sp qbar ⟶ S.X} (c : SFT.Cart u Y X) (hu : u ≫ S.π = 𝟙 _) :
    Y ⟶ X.post S.π where
  hom := c.hom
  over := by rw [SFT.post_π, ← Category.assoc, c.pb.w, Category.assoc, hu, Category.comp_id]

variable [ExpTheory] [Fintype n]
  {m : A.Mark (base S x) n} {m' : A.Mark (base S y) n}

def scan (av : A.AbVar) (x : S.pt qc) (m : A.Mark (base S x) n) (hi : m.Integral) :
    C(Mark.Torus n, (A.alg.post S.π).pt qc) :=
  (atFiber A.alg x).comp (m.torusHomeo av hi)

lemma scan_joint (av : A.AbVar) (u : Mark.Patch A (base S) n) :
    Continuous (fun t : u.U × Mark.Torus n => scan av _ (u.mark t.1) (u.integral _) t.2) :=
  continuous_induced_rng.mpr (u.joint.torus av.toGood u.integral)

structure Slice (av : A.AbVar) {x : S.pt qc} (m : A.Mark (base S x) n) where
  integral : m.Integral
  u : Sp qbar ⟶ S.X
  hu : u ≫ S.π = 𝟙 _
  B : AGp (Sp qbar)
  bv : B.AbVar
  cart : SFT.Cart u B.alg A.alg
  mark : B.Mark qc n
  hi : mark.Integral
  J : mark.J = m.J
  compat : ((includeFiber cart hu).an qc).comp (mark.torusHomeo bv hi) = scan av x m integral

lemma slice_qlift (av : A.AbVar) (s : S.pt qq)
    (m : A.Mark (base S (qlift s)) n) (hi : m.Integral) :
    Nonempty (Slice av m) := by
  let u := s.val.hom
  have hu : u ≫ S.π = 𝟙 _ := by
    have e := congrArg Scheme.pt.hom s.property
    simpa [qq, Sp.hom_pt, Scheme.pt.hom_pt] using e
  have hx : u.pt qc = base S (qlift s) := by
    simp only [base, qlift_val]
    ext
    simp [u, qc, Scheme.pt.hom_pt, Scheme.pt.hom_map, Sp.hom_pt]
  obtain ⟨m', hi', J, eq⟩ := m.cart_torus av hi (A.cart u) (av.baseChange u) hx
  refine ⟨hi, u, hu, _, av.baseChange u, (A.cart u).alg, m', hi', J, ?_⟩
  exact ContinuousMap.ext fun x => Subtype.ext (eq x)

variable {av : A.AbVar}

namespace Slice

variable (a : Slice av m)

abbrev incl (a : Slice av m) := includeFiber a.cart a.hu

open PSpace in
lemma embedding :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι)
      (e : A.alg.post S.π ⟶ rel ι _),
      IsClosedImmersion (a.incl ≫ e).hom := by
  obtain ⟨ι,_,f,hf⟩ := (isProjective_iff_rel A.alg).mp av.projective
  have := (SP.av a.bv).connected
  let g := f.hom ≫ relSnd ι S.X
  obtain ⟨i,_⟩ := exists_mem_chart (g
    (a.cart.hom (Classical.ofNonempty (α := (SP.av a.bv).alg.X))))
  refine ⟨ι, inferInstance, ⟨i⟩, relLift _ g, ?_⟩
  rw [comp_relLift]
  have pb := (relCart_comm_relLift a.cart g).pb
  rw [show relLift _ g = f from relLift_eta f] at pb
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) pb hf

variable [AnRegular] [DecidableEq n]

lemma monodromy (M : (Matrix n n ℤ)ˣ) (hm : m.Mon (base S) M) :
    ∃ h : a.B.alg.pt qc ≃ₜ a.B.alg.pt qc,
      LinearMap.toMatrix (a.mark.bettiAlg a.bv ℂ) (a.mark.bettiAlg a.bv ℂ)
        (pullH ℂ h 1) = (M.val.map (Int.castRingHom ℂ))ᵀ ∧
      ∀ i x, pullH ℂ h i (pullH ℂ (a.incl.an qc) i x) = pullH ℂ (a.incl.an qc) i x := by
  obtain ⟨b,hb⟩ := m.exists_torusBasis av a.integral
  let δ := ((m.changeZ M).torusHomeo av hm.integral).trans
    (m.torusHomeo av a.integral).symm
  let t := a.mark.torusHomeo a.bv a.hi
  let h := t.symm.trans (δ.trans t)
  have h1 (z) : m.torusHomeo av a.integral (δ z) =
      (m.changeZ M).torusHomeo av hm.integral z := Homeomorph.apply_symm_apply _ _
  have h2 (z) : t (δ z) = h (t z) := by simp [h]
  refine ⟨h, ?_, ?_⟩
  · exact (a.mark.conjugate_pull a.bv a.hi hb δ h h2).trans
      (m.transition_matrix av a.integral hb M δ h1)
  · intro i z
    let tc : C(Mark.Torus n, a.B.alg.pt qc) := t
    let hc : C(a.B.alg.pt qc, a.B.alg.pt qc) := h
    have e : (a.incl.an qc).comp (hc.comp tc) = scan av x (m.changeZ M) hm.integral := by
      refine ContinuousMap.ext fun w => (congrArg (a.incl.an qc) (h2 w).symm).trans ?_
      exact (DFunLike.congr_fun a.compat (δ w)).trans (congrArg (atFiber A.alg x) (h1 w))
    apply (pullH_bijective ℂ (t : C(Mark.Torus n, a.B.alg.pt qc)) t.isHomeomorph i).injective
    rw [← pullH_comp_apply, ← pullH_comp_apply, ← pullH_comp_apply, e,
      ← along (scan av) (scan_joint av) hm i, a.compat]

end Slice

end

/-- Family fixed-part assertion: on invariant tensors, the operator
yields the same coordinates at every slice related by transport. -/
def FixedVectors : Prop :=
  ∀ [ExpTheory] (g : Op)
    {S : SchFT qbar} [Smooth S.π] [IsAffine S.X] [ConnectedSpace (S.pt qc)]
    {A : AGp S.X} (av : A.AbVar)
    {n : Type} [Fintype n] [DecidableEq n]
    {x y : S.pt qc} {m : A.Mark (base S x) n} {m' : A.Mark (base S y) n}
    (_ : Mark.Reach (base S) m m') (a : Slice av m) (b : Slice av m')
    {d : ℕ} (v : (Fin d → n) → ℂ),
    Mark.Fixed (base S) m v →
    tp d (g.h1 a.bv a.mark).val *ᵥ v = tp d (g.h1 b.bv b.mark).val *ᵥ v

theorem ActionFamily.assemblyStep [AnRegular] (polar : ActionPolar) (fixed : FixedVectors) :
    ActionFamily := by
  intro _ g f hf k D τ ht ha F
  have := F.affine
  have := F.smooth
  have := F.connected
  let o := F.centerSample ht.1 ha
  obtain ⟨a⟩ := slice_qlift F.av F.o F.centerMark o.reach.integral
  obtain ⟨ι, _, _, e, he⟩ := a.embedding
  obtain ⟨P,hP⟩ := polar a.bv a.mark _ he
  refine f.stable_of_fixed_parts F o (P := P) ⟨?_,?_⟩ ?_ ?_
  · rw [← a.J]
    exact hP.pos
  · intro M hM
    obtain ⟨h,hU,hx⟩ := a.monodromy M hM
    have hp := hP.flat h (by
      intro z
      rw [SFT.comp_an, pullH_comp_apply, hx])
    simpa only [hU, transpose_transpose] using hp
  · rw [hf.value _ _ (a.J.trans o.eq), hf.chi]
    exact hP.similitude g
  · intro d v hv b c
    obtain ⟨B⟩ := slice_qlift F.av b.s b.marking b.reach.integral
    obtain ⟨C⟩ := slice_qlift F.av c.s c.marking c.reach.integral
    rw [hf.value B.bv _ (B.J.trans b.eq), hf.value C.bv _ (C.J.trans c.eq)]
    simp only [Op.homology, glDual_val, transpose_transpose,
      ← Matrix.coe_units_inv, inv_inv]
    exact fixed g F.av (b.reach.symm.trans c.reach) B C v (hv.transport b.reach)

end OAI.NumberTheory.Transcendence.MixedTate.Andre
