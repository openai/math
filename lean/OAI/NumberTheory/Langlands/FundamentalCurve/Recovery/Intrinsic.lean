module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Frobenius
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compass.Compass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Catenation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Slate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense

/-!
# Recovery upstairs: witness induced by any alignment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
namespace Recovery

open CategoryTheory Sites

variable {k : Type} [CommRing k]
  {G H : Ground} {D E : Display k}


/-- Candidate criterion, in addition to OrbitRules. -/
structure Candidate [ContinuousConstSMul G.Z G.Pt] (S : Deck D G.Z)
    (M : Marks G.Pt D) : Prop where
  simple : SimpleSite D
  marks : M.Unary S.move

@[implicit_reducible] def upstairs (v : View (Retag.refl k) D E) : DisplayMap D E where
  data := v.data
  map' := v.map
  base_map' := v.base_map
  map_id' := v.map_id
  map_comp' := v.map_comp

instance (v : View (Retag.refl k) D E) [IsDenseView v] :
    IsDense (upstairs v) where
  cartesian h j := (IsSiteView.vflat (F := v) ⟨j,h⟩).cartesian
  cover := IsDenseView.cover (F := v)
  full := IsDenseView.full (F := v)
  faithful := IsDenseView.faithful (F := v)


open Sites.Display

section
variable {S : Deck E G.Z} {P : Presentation D}
  {v : View (Retag.refl k) D S.quot} {L : Legend P v} {z} {w : P.Hom P}

private theorem patches (h : L.Turns w z) (U : E.Patch) :
    (U.restrict (S.move z)).view L.route = (U.view L.route).restrict w.siteMap := by
  refine Patch.ext fun X => ?_
  simpa using (U.map (h.bridge X)).symm

private theorem equations (h : L.Turns w z) (I : E.Eqn) :
    (I.restrict (S.move z)).view L.route = (I.view L.route).restrict w.siteMap := by
  refine Eqn.ext fun X => ?_
  simpa using (I.map (h.bridge X)).symm

end

variable [IsSite D] [IsSite E] {S : Deck D G.Z} {T : Deck E H.Z}
  {C : Display k} [IsSite C]
  {f : DisplayMap C S.quot} [IsDense f] {g : DisplayMap C T.quot} [IsDense g]
  (a : Deck.Alignment f.view g.view)

abbrev traces : TraceIso D E :=
  Ambient.traceComp (Ambient.overView a.source.route) (Ambient.overView a.target.route).symm

theorem traces_patch (U : D.Patch) :
    ((traces a).patch U).view a.target.route = U.view a.source.route :=
  (Patch.viewIso a.target.route).apply_symm_apply _

theorem traces_eqn (I : D.Eqn) :
    ((traces a).eqn I).view a.target.route = I.view a.source.route :=
  (Eqn.viewIso a.target.route).apply_symm_apply _

abbrev left : DisplayMap a.slates.site D := upstairs a.source.route
abbrev right : DisplayMap a.slates.site E := upstairs a.target.route

/-- The actual unary calibration witness induced by an alignment. -/
abbrev witness : UnaryWitness S.move T.move where
  toTraceIso := traces a
  motion := a.motion
  turn_patch z U := by
    apply (Patch.view_bijective a.target.route).1
    beta_reduce
    rw [traces_patch, patches (a.turn_source z), patches (a.turn_target z), traces_patch]
  turn_eqn z I := by
    apply (Eqn.view_bijective a.target.route).1
    beta_reduce
    rw [traces_eqn, equations (a.turn_source z), equations (a.turn_target z), traces_eqn]

theorem span (I) :
    Eqn.restrict I (left a) = ((witness a).eqn I).restrict (right a) :=
  (traces_eqn a I).symm

variable [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
  {M : Marks G.Pt D} {N : Marks H.Pt E}

theorem hasAlignment (m : Candidate S M) (n : Candidate T N) :
    Nonempty (Deck.Alignment f.view g.view) :=
  Deck.hasAlignment _ _ (S.universal m.simple) (T.universal n.simple)


variable [G.Places] [H.Places] [G.OrbitRules] [H.OrbitRules]

theorem readback [HaveReadback] (m : Candidate S M) (n : Candidate T N) :
    Nonempty (Readback (witness a) M N) :=
  HaveReadback.readback m.marks n.marks _

/-- Candidate label identification. In the concrete model this is identity. -/
structure Labels (G : Ground) [GalCompact G.K] [Stabilizers G.K] where
  points : PlacePt G.K ≃ₜ G.Pt
  act (z : G.Z) (x) : points (z • x) = z • points x

section
omit [G.OrbitRules] [H.OrbitRules] [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
omit [IsSite D] [IsSite E] [IsSite C] [IsDense f] [IsDense g]

-- Also for comparisons via another frame (possibly varying base fields),
-- provided they give motion matching our alignment. For a and its own
-- witness the matching e is just rfl.
variable {l l' : Type} [CommRing l] [CommRing l'] {X : Display l} {Y : Display l'}
  {U : G.Z → DisplayMap X X} {V : H.Z → DisplayMap Y Y}
  {MX : Marks G.Pt X} {MY : Marks H.Pt Y}
  {w : UnaryWitness U V} (r : Readback w MX MY) (e : w.motion = a.motion)

def motion : G.Z ≃ₜ* H.Z where
  toMulEquiv := a.motion
  continuous_toFun := e ▸ r.continuous
  continuous_invFun := e ▸ r.continuous_symm

theorem motion_time (z) : (motion a r e z).1 = z.1 := by
  change (a.motion z).1 = _
  rw [← e]
  exact Real.exp_injective (r.scale_eq z)

variable [GalCompact G.K] [GalCompact H.K] [Stabilizers G.K] [Stabilizers H.K]

def Aligned : Prop := ∀ z, TimeGroup.gal H.K (a.motion z) = TimeGroup.gal G.K z

variable (i : Labels G) (j : Labels H)

def points : PlacePt G.K ≃ₜ PlacePt H.K :=
  i.points.trans (r.pt.trans j.points.symm)

theorem points_act (z x) :
    points r i j (z • x) = motion a r e z • points r i j x := by
  apply j.points.injective
  rw [j.act]
  simp only [points,Homeomorph.trans_apply,i.act,Homeomorph.apply_symm_apply]
  rw [r.equivariant,e]
  rfl

variable [StabProjection G.K]

/-- After inner adjustment: recovery of all labels. -/
def compass (h : Aligned a) : Compass G.K H.K where
  z := motion a r e
  time := motion_time a r e
  gal := h
  pt := points r i j
  act := points_act a r e i j
  abv := same_abv _ _ (points_act a r e i j) h

variable [StabProjection H.K] [PrimeDistribution G.K] [PrimeDistribution H.K]
include i j r e

theorem adjust : ∃ z, Aligned (a.left z) := by
  obtain ⟨x, hx⟩ := conjugate_gal _ _ (motion_time a r e) (points_act a r e i j)
  obtain ⟨z, hz⟩ := TimeGroup.gal_surjective H.K x⁻¹
  refine ⟨z, fun w => ?_⟩
  rw [Deck.Alignment.left_motion, map_mul, map_mul, map_inv, hz]
  rw [show a.motion w = motion a r e w from rfl, hx]
  simp [mul_assoc]

end

variable [GalCompact G.K] [GalCompact H.K] [Stabilizers G.K] [Stabilizers H.K]
  [StabProjection G.K] [PrimeDistribution G.K] [StabProjection H.K] [PrimeDistribution H.K]
  (i : Labels G) (j : Labels H)

include i j

theorem aligned [HaveReadback] (m : Candidate S M) (n : Candidate T N) :
    ∃ a : Deck.Alignment f.view g.view, Aligned a := by
  obtain ⟨a⟩ := hasAlignment (f := f) (g := g) m n
  obtain ⟨r⟩ := readback a m n
  obtain ⟨z,h⟩ := adjust a r rfl i j
  exact ⟨_,h⟩

end Recovery
end OAI.NumberTheory.Langlands.FundamentalCurve
