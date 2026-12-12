module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.EtalePaths
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
import Mathlib.Algebra.AlgebraicCard
public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
public import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-!
# Comparing étale paths

Geometric finite étale covers. For a smooth connected variety
over qbar:
* Any element of a finite path action lifts to a marked fiber of
  a finite étale cover (by RET on the transitive sub-action).
* For any two rational points, natural translations on all
  cover fibers arise from homotopy classes up to profinite
  completion (compactness, product of covers, algebraic
  connected components). Hence exactly that completion, by
  finite action realization.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.Et

open CategoryTheory Limits AlgebraicGeometry Curves Analytic

variable {X : SchFT qbar}

public lemma pathConnected [Connectivity] (s : qbar →+* ℂ) [Smooth X.π]
    [ConnectedSpace X.X] :
    PathConnectedSpace (X.pt (Sp.pt s)) := by
  have := (Connectivity.conn_iff X (Sp.pt s)).mpr (by infer_instance)
  have slc := CManifold.slc (X.pt (Sp.pt s))
  exact .of_locallyPathConnectedSpace

private lemma pb {A B Z : SchFT qbar} (f : A ⟶ Z) (g : B ⟶ Z)
    {R : Type} [CommRing R] {t : (Sp qbar).pt R} (a : A.pt t) (b : B.pt t)
    (h : f.pt a = g.pt b) :
    ∃ c : (pullback f g).pt t, (pullback.fst f g).pt c = a ∧ (pullback.snd f g).pt c = b :=
  ⟨⟨(SFT.pullback_hom f g).ptLift a.val b.val (congrArg Subtype.val h), by
      erw [← (pullback.fst f g).pt_over, IsPullback.ptLift_fst]; exact a.property⟩,
    Subtype.ext ((SFT.pullback_hom f g).ptLift_fst _ _ (congrArg Subtype.val h)),
    Subtype.ext ((SFT.pullback_hom f g).ptLift_snd _ _ (congrArg Subtype.val h))⟩

namespace Cover

public instance (C : Cover X) [Smooth X.π] : Smooth C.V.π := by
  rw [← C.f.over]
  infer_instance

variable (C : Cover X) (s : qbar →+* ℂ) {x y : X.ratPt}

lemma finCovering : FinCovering (C.f.pt : C.V.pt (Sp.pt s) → _) :=
  .of_proper (C.f.hom.isProperMap_an C.f.over) (C.f.hom.isLocalHomeomorph_an C.f.over)

public lemma covering : IsCoveringMap (C.f.pt : C.V.pt (Sp.pt s) → _) :=
  (C.finCovering s).covering

private instance ptFinite (w : X.pt (Sp.pt s)) :
    Finite (Pfiber C.f.pt w) :=
  (C.finCovering s).finite_fiber w

lemma inc_bijective [Connectivity] : Function.Bijective (C.inc (x := x) s) := by
  constructor
  · exact fun u v h =>
      Fiber.ext (C.V.ratMap_injective (Sp.pt s) (congrArg Subtype.val h))
  intro w
  let f := C.f
  let g := X.ratEquiv x
  let T := pullback f g
  let p := pullback.fst f g
  have proj (a : T.ratPt) : f.pt (p.pt a) = x := by
    rw [← SFT.pt_comp, pullback.condition, SFT.pt_comp]
    exact SFT.pt_sectionEquiv ..
  have over (a : T.pt (Sp.pt s)) :
      f.pt (p.pt a) = X.ratMap (Sp.pt s) x := by
    rw [← SFT.pt_comp, pullback.condition, SFT.pt_comp]
    exact SFT.ratEquiv_pt ..
  let q (a : T.pt (Sp.pt s)) : Pfiber C.f.pt (X.ratMap (Sp.pt s) x) := ⟨_, over a⟩
  have cq : Continuous q := (p.continuous_pt _).subtype_mk _

  have H (a : T.pt (Sp.pt s)) : q a ∈ Set.range (C.inc (x := x) s) := by
    refine (Connectivity.dense_rat _ _).induction_on a ((Set.toFinite _).isClosed.preimage cq)
      (fun b => ?_)
    exact ⟨⟨_, proj b⟩, Subtype.ext (SFT.pt_ratMap _ p b).symm⟩
  obtain ⟨t, h, -⟩ := pb f g w.val (SFT.basePt (Sp.pt s))
    (Eq.trans w.property (SFT.ratEquiv_pt ..).symm)
  exact (show q t = w from Subtype.ext h) ▸ H t

public def action : PathAction (fun w : X.pt (Sp.pt s) => Pfiber C.f.pt w) :=
  Covering.action (C.covering s)

/-! Every point of a cover lifts to a connected cover. -/

variable [Smooth X.π] in
lemma lift_connected (u : C.Fiber x) :
    ∃ (D : Cover X) (_ : ConnectedSpace D.V.X)
      (i : D.V ⟶ C.V) (h : i ≫ C.f = D.f) (v : D.Fiber x),
      push i h v = u := by
  have hc := C.V.π.isClopen_component_of_smooth
    (irreducibleComponent_mem_irreducibleComponents u.val.val.support)
  let U : C.V.X.Opens := ⟨_, hc.isOpen⟩
  let i := C.V.openImm U
  have : IsClosedImmersion i.hom :=
    .of_isPreimmersion _ (by change IsClosed (Set.range U.ι); rw [U.range_ι]; exact hc.isClosed)
  let D := { V := C.V.openSub U, f := i ≫ C.f,
             fin := by rw [SFT.comp_hom]; infer_instance,
             et := by rw [SFT.comp_hom]; infer_instance : Cover X }
  obtain ⟨v,hv⟩ := (i.ratPt_mem_range u.val).mpr (by
    change _ ∈ Set.range U.ι
    rw [U.range_ι]
    exact mem_irreducibleComponent)
  have e : D.f.pt v = x := by
    change (i ≫ C.f).pt v = x
    rw [SFT.pt_comp, hv, u.eq]
  exact ⟨D, isConnected_iff_connectedSpace.mp
    isIrreducible_irreducibleComponent.isConnected, i, rfl, ⟨v,e⟩, Fiber.ext hv⟩

lemma pair (D : Cover X) (u : C.Fiber x) (v : D.Fiber x) :
    ∃ (E : Cover X) (i : E.V ⟶ C.V) (j : E.V ⟶ D.V)
      (h : i ≫ C.f = E.f) (k : j ≫ D.f = E.f) (w : E.Fiber x),
      push i h w = u ∧ push j k w = v := by
  let i := pullback.fst C.f D.f
  let j := pullback.snd C.f D.f
  have : IsFinite i.hom := MorphismProperty.of_isPullback
    (P := @IsFinite) (SFT.pullback_hom _ _).flip inferInstance
  have : Etale i.hom := MorphismProperty.of_isPullback
    (P := @Etale) (SFT.pullback_hom _ _).flip inferInstance
  let E := { V := _, f := i ≫ C.f,
             fin := by rw [SFT.comp_hom]; infer_instance,
             et := by rw [SFT.comp_hom]; infer_instance : Cover X }
  obtain ⟨w,hw,hv⟩ := pb _ _ u.val v.val (u.eq.trans v.eq.symm)
  exact ⟨E,i,j,rfl,pullback.condition.symm,⟨w, by
    change (i ≫ C.f).pt w = x
    rw [SFT.pt_comp,hw,u.eq]⟩, Fiber.ext hw, Fiber.ext hv⟩

variable [Connectivity]

def incE (x : X.ratPt) : C.Fiber x ≃ Pfiber C.f.pt (X.ratMap (Sp.pt s) x) :=
  Equiv.ofBijective _ (C.inc_bijective s)

def carry (p : completion s x y) : C.Fiber x ≃ C.Fiber y :=
  (C.incE s x).trans (((C.action s).proAct p).trans (C.incE s y).symm)

lemma inc_carry (p : completion s x y) (u : C.Fiber x) :
    C.inc s (C.carry s p u) = (C.action s).proAct p (C.inc s u) :=
  (C.incE s y).apply_symm_apply _

lemma natural (p : completion s x y) {D : Cover X} (g : C.V ⟶ D.V)
    (e : g ≫ D.f = C.f) (u : C.Fiber x) :
    D.carry s p (push g e u) = push g e (C.carry s p u) := by
  have h (a : C.V.pt (Sp.pt s)) : D.f.pt (g.pt a) = C.f.pt a := by
    rw [← SFT.pt_comp, e]
  have t : (C.action s).Map (D.action s) (Covering.fiberOver h) :=
    Covering.map_fiberOver _ _ (g.continuous_pt _) h
  have k {x} (u : C.Fiber x) :
      Covering.fiberOver h _ (C.inc s u) = D.inc s (push g e u) :=
    Subtype.ext (SFT.pt_ratMap _ g u.val)
  apply (D.inc_bijective s).1
  rw [inc_carry, ← k, t.proAct, ← inc_carry, k]

end Cover

section

variable [Connectivity] (s : qbar →+* ℂ) {x y : X.ratPt}

def trail (p : completion s x y) : Trail x y where
  tr C := C.carry s p
  natural := fun {_ _} => Cover.natural _ s p

lemma continuous_trail : Continuous (trail s : completion s x y → _) :=
  (Trail.continuous_iff _).mpr fun C u =>
    (((C.action s).lc (C.inc s u)).comp (C.incE s y).symm).continuous

lemma byMonodromy_trail :
    ByMonodromy s (x := x) (y := y) (trail s ∘ ProPath.of) := by
  intro C h u p
  change _ = C.inc s (C.carry s (.of p) u)
  rw [C.inc_carry, PathAction.proAct_of]
  rfl

variable (τ : Trail x y)

def test (r : Σ C : Cover X, C.Fiber x) : Set (completion s x y) :=
  {p | (trail s p).tr r.1 r.2 = τ.tr r.1 r.2}

lemma test_closed (r) : IsClosed (test s τ r) :=
  isClosed_eq ((Trail.continuous_tr ..).comp (continuous_trail s)) continuous_const

lemma test_sub {C D : Cover X} (i : C.V ⟶ D.V) (e : i ≫ D.f = C.f)
    (u : C.Fiber x) :
    test s τ ⟨C,u⟩ ⊆ test s τ ⟨D,Cover.push i e u⟩ := by
  intro p hp
  exact ((trail s p).natural i e u).trans ((congrArg _ hp).trans (τ.natural i e u).symm)

variable [Smooth X.π]

lemma test_nonempty (r) : (test s τ r).Nonempty := by
  obtain ⟨C,u⟩ := r
  obtain ⟨D,hD,i,e,v,rfl⟩ := C.lift_connected u
  have : PathConnectedSpace (D.V.pt (Sp.pt s)) := pathConnected s
  obtain ⟨p,hp⟩ := (Covering.exists_monodromy_eq (D.covering s) (D.inc s v)
    (D.inc s (τ.tr D v))).mpr (PathConnectedSpace.joined ..)
  exact ⟨.of p, test_sub s τ i e v <| (D.inc_bijective s).1
    ((byMonodromy_trail s D _ v p).symm.trans hp)⟩

lemma trail_surjective : Function.Surjective (trail s : completion s x y → _) := by
  intro τ
  have : Nonempty (Σ C : Cover X, C.Fiber x) :=
    ⟨⟨{ V := X, f := 𝟙 X,
         fin := by rw [SFT.id_hom]; infer_instance,
         et := by rw [SFT.id_hom]; infer_instance }, ⟨x, SFT.pt_id _⟩⟩⟩
  have hd : Directed (· ⊇ ·) (test s τ) := by
    rintro ⟨C,u⟩ ⟨D,v⟩
    obtain ⟨E,i,j,h,k,w,rfl,rfl⟩ := C.pair D u v
    exact ⟨⟨E,w⟩, test_sub s τ i h w, test_sub s τ j k w⟩
  obtain ⟨p,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hd
    (test_nonempty s τ) (fun r => (test_closed s τ r).isCompact) (test_closed s τ)
  exact ⟨p, by ext C u; exact Set.mem_iInter.mp h ⟨C,u⟩⟩

end

/-! ## Realizing finite path orbits -/

section Orbit

variable {Z : Type} [TopologicalSpace Z] {F : Z → Type}
  (T : PathAction F) {x : Z} (a : F x)

abbrev orbit (y) := {b : F y // ∃ p, T.act p a = b}

def orbitAction : PathAction (orbit T a) where
  act p :=
    { toFun b := ⟨T.act p b.val, by
        obtain ⟨q,h⟩ := b.property
        exact ⟨q.trans p, by rw [T.act_trans,h]⟩⟩
      invFun b := ⟨T.act p.symm b.val, by
        obtain ⟨q,h⟩ := b.property
        exact ⟨q.trans _, by rw [T.act_trans,h]⟩⟩
      left_inv _ := Subtype.ext (by simp)
      right_inv _ := Subtype.ext (by simp) }
  act_trans p q b := Subtype.ext (T.act_trans p q b.val)

variable {E : Type} [TopologicalSpace E] {f : E → Z}

lemma orbit_connected [LocallyPathConnectedSpace Z] {hf : IsCoveringMap f}
    (i : (Covering.action hf).Iso (orbitAction T a)) : ConnectedSpace E := by
  rw [Covering.connected_iff hf]
  refine ⟨⟨x,⟨(i.e x).symm ⟨a, .refl x, by simp⟩⟩⟩, fun y z b c => ?_⟩
  obtain ⟨p,hp⟩ := (i.e y b).property
  obtain ⟨q,hq⟩ := (i.e z c).property
  refine ⟨p.symm.trans q, (i.e z).injective ((i.commutes _ _).symm.trans (Subtype.ext ?_))⟩
  change T.act _ _ = _
  rw [← hp, ← hq, T.act_trans]
  simp

end Orbit

variable [Connectivity] [FiniteRET] [Smooth X.π] [ConnectedSpace X.X]
  (s : qbar →+* ℂ) {x y : X.ratPt}

/-- A finite action, one element, algebraized. -/
public lemma realize {F : X.pt (Sp.pt s) → Type} (T : PathAction F)
    (a : F (X.ratMap (Sp.pt s) x)) (h : Finite (F (X.ratMap (Sp.pt s) x))) :
    ∃ (C : Cover X) (_ : ConnectedSpace C.V.X) (u : C.Fiber x) (g : ∀ z, Pfiber C.f.pt z → F z),
      (Covering.action (C.covering s)).Map T g ∧ g _ (C.inc s u) = a := by
  have slc := CManifold.slc (X.pt (Sp.pt s))
  have conn : PathConnectedSpace (X.pt (Sp.pt s)) := pathConnected s
  have hz (z) : Finite (F z) := Finite.of_equiv _ (T.act (.mk
    (PathConnectedSpace.somePath (X.ratMap (Sp.pt s) x) z)))
  obtain ⟨E,t,p,hp,⟨i⟩⟩ := (orbitAction T a).exists_finCovering
  have := orbit_connected T a i.symm
  have ct : Countable qbar := show (qbar : Set ℂ).Countable from
    (Algebraic.countable ℚ ℂ).mono (fun _ h => mem_algebraicClosure_iff.mp h)
  obtain ⟨Y,f,e,hfin,het,w⟩ := FiniteRET.algebraize p hp.covering hp.finite_fiber
  let C : Cover X := { V := Y, f := f, fin := hfin, et := het }
  have hc : ConnectedSpace Y.X := (Connectivity.conn_iff Y (Sp.pt s)).mp
    (e.surjective.connectedSpace e.continuous)
  have w' (v : Y.pt (Sp.pt s)) : p (e.symm v) = C.f.pt v := by
    rw [← w, Function.comp_apply, e.apply_symm_apply]
  let b := i.e _ ⟨a, .refl _, by simp⟩
  obtain ⟨u,hu⟩ := (C.inc_bijective s (x := x)).2
    ⟨e b.val,(congrFun w b.val).trans b.property⟩
  refine ⟨C,hc,u,fun z v => (i.symm.e z (Covering.fiberOver w' z v)).val, ?_, ?_⟩
  · intro k l q v
    dsimp only
    rw [← (Covering.map_fiberOver (C.covering s) hp.covering e.symm.continuous w') q v]
    exact congrArg Subtype.val (i.symm.commutes ..)
  · have hb : Covering.fiberOver w' _ (C.inc s u) = b := by
      rw [hu]
      exact Subtype.ext (e.symm_apply_apply b.val)
    dsimp only
    rw [hb]
    simp [b]

lemma trail_injective : Function.Injective (trail s : completion s x y → _) := by
  intro p q h
  apply ProPath.ext
  intro F hF T a
  obtain ⟨C,_,u,g,hg,rfl⟩ := realize s (x := x) T a hF
  change (C.action s).Map T g at hg
  rw [hg.proAct, hg.proAct, ← C.inc_carry, ← C.inc_carry]
  change g _ (C.inc s ((trail s p).tr C u)) = _
  rw [h]
  rfl

public theorem compare : Compare X s := by
  refine ⟨fun C => ⟨C.covering s,fun x => C.inc_bijective s⟩,fun x y => ⟨?_,?_⟩⟩
  · exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (trail s) ⟨trail_injective s,trail_surjective s⟩)
      (continuous_trail s)
  · exact byMonodromy_trail s

public lemma inc_exists : ∃ inc : paths s x y → Trail x y, ByMonodromy s inc := by
  obtain ⟨e,h⟩ := (compare s).2 x y
  exact ⟨_,h⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.Et
