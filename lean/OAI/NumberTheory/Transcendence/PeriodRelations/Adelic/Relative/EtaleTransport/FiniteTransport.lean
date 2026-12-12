module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Monodromy

/-!
# Two sources of genuine finite transports

* `singleReel`: the curve computation.
* `properReel`: smooth proper cells, from Deep/Lisse.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Cell Curves Arch Site

variable {A : Type} [CommRing A] {X : Cell (SchFT A)} {i : ℤ}
section
variable [ArtinKit]

abbrev Legs (X : Cell (SchFT A)) := ∀ x : Pt A, X.Leg (toGeomPt x)

structure Reel (L : Legs X) (solid : Solid X) (i : ℤ) where
  tr (m : ℕ) [NeZero m] {x y} (w : Wire x y) :
    (L x).cell.Het (ZMod m) i ≃+ (L y).cell.Het (ZMod m) i
  refl (m) [NeZero m] (x) (v) : tr m (x := x) (.refl _) v = v
  trans (m) [NeZero m] {x y z} (w : Wire x y) (r : Wire y z) (v) :
    tr m (w.trans r) v = tr m r (tr m w v)
  lc (m) [NeZero m] (x y) : IsLocallyConstant (tr m (x := x) (y := y))
  post {m n} [NeZero m] [NeZero n] {x y} (a : ZMod m →+ ZMod n) (w : Wire x y) (v) :
    (L y).cell.postEX (SFT.forget _) i a (tr m w v) =
      tr n w ((L x).cell.postEX (SFT.forget _) i a v)
  walk (m) [NeZero m] {x y} (p : πpath x y) (v) :
    observe (L y) m i (tr m (walkWire p) v) =
      solid.tr (ZMod m) i p (observe (L x) m i v)
  emb (m) [NeZero m] {x y} (e : EtEmbedding (toGeomPt x) (toGeomPt y))
    (k : Along (L y).cell (L x).cell (Sp.map e.hom))
    (hk : k.base ≫ (L x).arrow.base = (L y).arrow.base) (v) :
    tr m (x := x) (y := y) e.path v = k.pullHet (ZMod m) i v

attribute [local irreducible] Along.pullHet CxSh.god CxSh.sectionCx Geom.pushCx

section Proper

abbrev taut (X : Cell (SchFT A)) : Legs X :=
  fun _ => ⟨_,_,X.isCart_bc _⟩

variable [EtCellPBC.{0}] [SmoothGeneric]
  [IsDomain A] [Algebra ℚ A] [Algebra.Smooth ℚ A]

def properReel (solid : Solid X) (i : ℤ) (L : Legs X)
    (sm : ∀ j, Smooth (X.X j).π) (pr : ∀ j, IsProper (X.X j).π) :
    Reel L solid i := by
  let f := Sp.map (algebraMap ℚ A)
  have : Smooth f := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  have h (m : ℕ) [NeZero m] : X.EtReady (ZMod m) i := by
    have := Algebra.FiniteType.isNoetherianRing ℚ A
    have := embeddable (K := ℚ)
    obtain ⟨x,-⟩ := centers f (genericPoint (Sp A))
    have : Finite (X.HB x (ZMod m) i) := Module.finite_of_finite (ZMod m)
    exact ready_of_smooth pr sm m
      (by simpa using (isUnit_iff_ne_zero.mpr (NeZero.ne (m : ℚ))).map (algebraMap ℚ A))
      i (L x) (Finite.of_injective _ (bijective_observe _ _ _).injective)
  exact {
    tr := fun m _ _ _ w => ((h m).trHet _ _ w).toAddEquiv
    refl := fun m _ x v => DFunLike.congr_fun ((h m).trHet_refl (L x)) v
    trans := fun m _ _ _ _ w r v => (h m).trHet_trans_apply _ _ _ w r v
    lc := fun m _ x y => ((h m).locallyConstant_trHet (L x) (L y)).comp (·.toAddEquiv)
    post := fun a w v => (h _).postEX_trHet _ _ (h _) w a v
    emb := fun m _ _ _ => (h m).trHet_embedding _ _
    walk := by
      intro m _ x y p v
      refine (congrArg (X.relEB _ _ _) ((h m).tr_stalk (L x) (L y)
        (walkWire p) v).symm).trans ?_
      exact (h m).relEB_tr f (.id _) (Sp.pt (algebraMap ℚ ℂ))
        (fun _ => Function.LeftInverse.injective Sp.pt_toRingHom (Subsingleton.elim ..))
        solid p _
  }

end Proper

end

attribute [local irreducible] Along.pullHet CxSh.god CxSh.sectionCx Geom.pushCx

namespace Returns

variable {Y : SchFT A} (r : Returns Y) (i : ℤ)
variable (m : ℕ) [NeZero m] {x y z : Pt A}

def gate (x : Pt A) :=
  AddEquiv.ofBijective (edgeCell Y m i x) (edgeCell_of (r.edge_iso m i x))

def run (w : Wire x y) :
    (leg Y x).cell.Het (ZMod m) i ≃+ (leg Y y).cell.Het (ZMod m) i :=
  (r.gate i m x).symm.trans ((w.trAdd (r.lisse m i)).trans (r.gate i m y))

lemma run_edge (w : Wire x y) (v) :
    r.run i m w (edgeCell Y m i x v) = edgeCell Y m i y (w.tr (r.lisse m i) v) :=
  congrArg (edgeCell Y m i y ∘ w.tr (r.lisse m i)) ((r.gate i m x).symm_apply_apply v)

include r in
lemma surj_edge (x : Pt A) : Function.Surjective (edgeCell Y m i x) :=
  (r.gate i m x).surjective

lemma run_trans (w : Wire x y) (u : Wire y z) (v) :
    r.run i m (w.trans u) v = r.run i m u (r.run i m w v) := by
  obtain ⟨v,rfl⟩ := r.surj_edge i m x v
  rw [run_edge,run_edge,run_edge,FPath.tr_trans]
  rfl

lemma run_lc : IsLocallyConstant (r.run i m (x := x) (y := y)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro w
  filter_upwards [(FPath.locallyConstant_tr (r.lisse m i)).eventually_eq w] with v hv
  ext a
  obtain ⟨a,rfl⟩ := r.surj_edge i m x a
  rw [run_edge,run_edge,hv]

lemma run_post (n : ℕ) [NeZero n] (a : ZMod m →+ ZMod n) (w : Wire x y) (v) :
    (single (fiber Y y)).postEX (SFT.forget _) i a (r.run i m w v) =
      r.run i n w ((single (fiber Y x)).postEX (SFT.forget _) i a v) := by
  obtain ⟨v,rfl⟩ := r.surj_edge i m x v
  rw [run_edge, edgeCell_nat, edgeCell_nat, run_edge]
  exact congrArg _ (w.tr_map (r.lisse m i) (r.lisse n i) ((up Y a).H i).map v).symm

variable {K : Type} [Field K] (f : Sp A ⟶ Sp K) [Smooth f]

include f in
lemma run_emb (e : EtEmbedding (toGeomPt x) (toGeomPt y))
    (k : Along (leg Y y).cell (leg Y x).cell (Sp.map e.hom))
    (hk : k.base ≫ (leg Y x).arrow.base = (leg Y y).arrow.base) (v) :
    r.run i m (x := x) (y := y) e.path v = k.pullHet (ZMod m) i v := by
  obtain ⟨d,h⟩ := lift_cart (Y.cart x.hom) e.comm (Y.cart y.hom)
  have eq : k = Along.singleCart d :=
    (leg Y x).cart.hom_ext (hk.trans
      (cart_comp_base d _ _ e.comm h).symm)
  obtain ⟨v,rfl⟩ := r.surj_edge i m x v
  rw [run_edge, eq]
  apply (one m i (fiber Y y)).injective
  rw [one_edgeCell, one_pull, one_edgeCell]
  exact (edge_embed f (r.lisse ..) e d h v).symm

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] [ArtinKit]

-- Bind f, r explicitly.
def singleReel (r : Returns Y) (i : ℤ) (f : Sp A ⟶ Sp K) [Smooth f]
    (solid : Solid (single Y)) :
    Reel (leg Y) solid i where
  tr := r.run i
  refl m _ x v := by
    obtain ⟨v,rfl⟩ := r.surj_edge i m x v
    rw [run_edge, FPath.tr_refl]
    rfl
  trans m _ := r.run_trans i m
  lc m _ _ _ := r.run_lc i m
  post := fun a => r.run_post i _ _ a
  walk m _ x y p v := by
    obtain ⟨v,rfl⟩ := r.surj_edge i m x v
    rw [run_edge]
    exact (follows f solid (r.edge_iso m i)).choose_spec x y p v
  emb m _ := r.run_emb i m f

end Returns

/-! Adic passage as for proper cells in Deep/Lisse. -/
namespace Reel

open Deep

variable [ArtinKit] {L : Legs X} {solid : Solid X} (r : Reel L solid i) {x y z : Pt A}
variable (p : ℕ) [Fact p.Prime]

def ride (w : Wire x y) : ATower.Hom ((L x).cell.etTower p i) ((L y).cell.etTower p i) where
  f j := (r.tr (p^j) w).toAddMonoidHom
  comm e := r.post ((ATower.base p).map e) w

lemma ride_refl (x : Pt A) : r.ride p (x := x) (.refl _) = .id _ :=
  ATower.Hom.ext fun _ => r.refl _ x

lemma ride_trans (w : Wire x y) (q : Wire y z) :
    r.ride p (w.trans q) = (r.ride p q).comp (r.ride p w) :=
  ATower.Hom.ext fun _ => r.trans _ w q

lemma ride_emb (e : EtEmbedding (toGeomPt x) (toGeomPt y))
    (k : Along (L y).cell (L x).cell (Sp.map e.hom))
    (hk : k.base ≫ (L x).arrow.base = (L y).arrow.base) :
    r.ride p (x := x) (y := y) e.path = k.pullEtTower p i :=
  ATower.Hom.ext fun _ => r.emb _ e k hk

local notation "idC" => Sp.pt (RingHom.id ℂ)

variable (L i solid) in
omit [ArtinKit] in
lemma cast_tr (R : Type) [CommRing R] (q : πpath x y) (v) :
    X.castB y i ℤ R (solid.tr ℤ i q v) = solid.tr R i q (X.castB x i ℤ R v) :=
  solid.postS_tr ℤ i (algebraMap ℤ R).toAddMonoidHom q v

variable (L i) in
abbrev integral (x : Pt A) (v) :=
  (L x).cell.BETZ idC p i ((L x).arrow.pullB ℤ i (pt_idC x) v)

variable (L i) in
omit [ArtinKit] in
lemma cast_leg (R : Type) [CommRing R] (x : Pt A) (v) :
    (L x).cell.castB idC i ℤ R ((L x).arrow.pullB ℤ i (pt_idC x) v) =
      (L x).arrow.pullB R i (pt_idC x) (X.castB x i ℤ R v) :=
  (L x).arrow.postS_pullB i _ (algebraMap ℤ R).toAddMonoidHom v

variable (L i) in
lemma cast_etLift (x : Pt A) (v) :
    (L x).arrow.etLift p i (pt_idC x) (X.castB x i ℤ ℚ v) =
      ((L x).cell.etTower p i).toRat (integral i L p x v) := by
  rw [Along.etLift_apply, ← cast_leg, BET_castB]

variable (L i) in
lemma observe_integral (x : Pt A) (v) (n : ℕ) :
    observe (L x) (p^n) i (integral i L p x v n) =
      X.castB x i ℤ (ZMod (p^n)) v := by
  apply ((L x).cart.bijective_pullB _ _ (pt_idC x)).injective
  rw [observe_pull]
  exact (EB_BETZ ..).trans (cast_leg ..)

lemma ride_integral (q : πpath x y) (v) :
    (r.ride p (walkWire q)).lim (integral i L p x v) =
      integral i L p y (solid.tr ℤ i q v) := by
  refine ATower.Lim.ext fun n => (bijective_observe (L y) (p^n) i).injective ?_
  refine (r.walk _ q (integral i L p x v n)).trans ?_
  erw [observe_integral, observe_integral, cast_tr]

lemma ride_etLift (q : πpath x y) (v : X.HB x ℚ i) :
    (r.ride p (walkWire q)).rat ((L x).arrow.etLift p i (pt_idC x) v) =
      (L y).arrow.etLift p i (pt_idC y) (solid.tr ℚ i q v) := by
  let tr : X.HB x ℚ i ≃ₗ[ℚ] X.HB y ℚ i := solid.tr ℚ i q
  change _ = (L y).arrow.etLift p i (pt_idC y) (tr v)
  induction v using (X.isBaseChange_castB x i ℤ ℚ).inductionOn with
  | add _ _ u v => simp only [map_add, u, v]
  | smul _ _ ih => rw [map_smul tr, map_smulₛₗ, map_smul, map_smulₛₗ, ih]
  | tmul v =>
    refine Eq.trans ?_ (congrArg ((L y).arrow.etLift p i (pt_idC y)) (cast_tr _ solid ℚ q v))
    erw [cast_etLift, cast_etLift, ATower.Hom.rat_toRat, ride_integral]

end Reel

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
