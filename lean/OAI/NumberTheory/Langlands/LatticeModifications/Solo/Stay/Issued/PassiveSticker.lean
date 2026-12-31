module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp.Shares
public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Quotes
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.LatticeModifications.HorizonImprint
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Sew
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Accrual via passive specialization for a passive mask

We specialize on subobjects on the passive issued wire directly.
This means pull back to the raw object, then specialize: first to
the horizontal wire system (`read`), then to the donor one (`turn`).
On a sticker whose mask is given by annual *passive* subobjects, this
gives an equivalent test of accrual, without battery exposure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith Supply Stereo Filter Cuisine.Tide Stamp Anchor ArithmeticShtukas Choreo

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} (P : Stay W)
  {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ}
  {I : Type} {U : UFrame I}
  (m : (P.seat.script.theme I).Records)

abbrev model := P.seat.dress.m

abbrev specialize :=
  P.turn.op.comp (model P).read

/-- Specialize a subobject on an issued wire `Y`, via its pullback to the raw object `X`. -/
abbrev negative {X : W.bg.N.op} {Y}
    (v : Mor ((model P).wire X) Y) (b : Sb Y) : P.out.sys.op.pred X :=
  specialize P (v.pull b)

variable (z : Buoy I W.bg.N.op)
variable [Reamp.{0}]

abbrev shot (i : I) := (Stamp.radio P m z i).shot

abbrev packet (i : I) :=
  (model P).wire.contract (shot P m z i).cell

/-- Annual passive issuance: the shot in the model category. -/
abbrev issue (i : I) : Mor ((model P).wire (src P m z i)) (packet P m z i) :=
  (model P).wire.contract.map (shot P m z i).fire

/-- Realize subobjects on the issued wire. -/
abbrev realize (b : ∀ i, Sb (packet P m z i)) : (Stamp.radio P m z).Domain :=
  fun i => P.seat.dress.console.w.F.sub (b i)

abbrev preimage (b : ∀ i, Sb (packet P m z i)) (i : I) :=
  (model P).read ((issue P m z i).pull (b i))

lemma neg_realize (b : ∀ i, Sb (packet P m z i)) (i : I) :
    neg P m z (realize P m z b) i =
    P.seat.dress.direct.base (preimage P m z b i) := by
  apply Eq.trans _ (P.seat.dress.special_sub (preimage P m z b i)).symm
  rw [preimage, WireSys.Model.cut_read, P.seat.dress.console.scales.exact.sub_pull]
  rfl

/-- If `f` is already passive (or close), no exposure needed. -/
lemma shares_passive (f : Bank P m z) (g : ∀ i, P.seat.sys.op.pred (src P m z i))
    (h : Like U f (fun i => P.seat.dress.direct.base (g i)))
    (p : DomainLog P m z) :
    Shares P U m z f p ↔ Like U (fun i => P.turn.op (g i)) (develop P m z p) := by
  apply shares_test
  intro cs s cl
  have e : Like U (fun i => P.turn.op (s i))
      (fun i => P.out.sys.op.ten.lcyl (W.M.bat (cs i)) (P.turn.op (g i))) := by
    refine (Like.compare ?_).mpr h
    intro i
    rw [← cl, ← P.seat.dress.direct.close_lcyl (cs i),
      ← WireSys.Emb.app_lcyl, WireSys.Emb.dist_app]
    exact ((P.seat.dress.direct.hide _).dist_app ..).symm
  refine (show Witness U s p ↔ Like U _ _ from
    ⟨fun w => e.symm.trans w, fun w => e.trans w⟩).trans ?_
  refine Like.compare fun i => ?_
  rw [explicitImage, WireSys.dist_lcyl, ← P.turn.op.mass_eq,
    P.seat.dress.direct.small, one_mul]

section Vote
variable [Serre.Available.{0}]

lemma neg_like (ok : ((Stamp.radio P m z).table U).Ok)
    (x y : (Stamp.radio P m z).Domain)
    (e : ((Stamp.radio P m z).table U).vote x = ((Stamp.radio P m z).table U).vote y) :
    Like U (neg P m z x) (neg P m z y) := by
  have u := ((Stamp.radio P m z).table U).resonance ok x y
  rw [e, dist_self] at u
  refine squeeze_zero (fun _ => dist_nonneg) ?_ u
  intro i
  dsimp only [neg]
  erw [Porthole.dist_tag, Shot.w, div_one]
  exact Mor.dist_pull_le ..

variable [VelocityKit.{0}]

theorem passive_sticker (ok : ((Stamp.radio P m z).table U).Ok)
    (Ω : Plaque S) (b : ∀ i, Sb (packet P m z i)) :
    P.Accrues t θ j U m z Ω (((Stamp.radio P m z).table U).vote (realize P m z b)) ↔
    ∃ p, Earned P t θ j U m z Ω p ∧
      Like U (fun i => negative P (issue P m z i) (b i)) (develop P m z p) := by
  have simple : Like U (neg P m z (realize P m z b))
      (fun i => P.seat.dress.direct.base (preimage P m z b i)) := by
    rw [funext (neg_realize P m z b)]
    exact Like.refl _
  constructor
  · rintro ⟨x, e, p, earn, share⟩
    exact ⟨p, earn, (shares_passive P m z _ (preimage P m z b)
      ((neg_like P m z ok _ _ e).trans simple) p).mp share⟩
  · rintro ⟨p, earn, like⟩
    exact ⟨_, rfl, p, earn, (shares_passive P m z _ (preimage P m z b) simple p).mpr like⟩

end Vote

/-! ### The issued wire as a quotient -/

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Reamp] in
private lemma quotient_spec
    {K : Ac.{0}} [Tensor K] {S : WireSys K} (M : S.Model)
    {C U : K} {Y Z : M.wire.Expansion}
    (f : Mor (M.wire.expand C) Y)
    (l : Mor (Y ⊗ₒ M.wire.expand U) Z)
    (p : S.pred C) (hf : f.SplitEpi) (hl : l.IsIso)
    (hk : (M.wire.contract.map f).ker = M.cut p) :
    let v := M.wire.contract.map
      ((M.wire.expand.mul _ _).inv ≫ₐ f ▷ₐ M.wire.expand U ≫ₐ l)
    v.Epic ∧ v.ker = M.cut (S.ten.cyl U p) := by
  intro v
  let G := M.wire.contract
  let u := M.wire.expand U
  have ep : (G.map f).Epic := by
    obtain ⟨g,e⟩ := hf
    refine Mor.Epic.of_seq (f := G.map g) ?_
    rw [← G.map_seq, e, G.map_aid]
    exact (Mor.IsIso.aid _).epic
  let a := (G.mul Y u).hom ≫ₐ G.map l
  have iso : a.IsIso := (G.mul Y u).hom_isIso.seq (G.map_isIso hl)
  let e := G.mul (M.wire.expand C) u
  have eq : e.hom ≫ₐ v = G.map f ▷ₐ G u ≫ₐ a := by
    change e.hom ≫ₐ G.map (aid _ ≫ₐ f ▷ₐ u ≫ₐ l) = _ ≫ₐ _ ≫ₐ _
    rw [← Mor.seq_assoc (G.map f ▷ₐ G u), G.mul_nat_right, Mor.seq_assoc,
      Mor.aid_seq, G.map_seq]
  constructor
  · apply Mor.Epic.of_seq (f := e.hom)
    rw [eq]
    exact (ep.tensor (Mor.IsIso.aid _).epic).seq iso.epic
  · rw [WireSys.Emb.app_cyl, ← hk]
    change v.ker = e.hom.push ((tRight (G u)).sub (G.map f).ker)
    apply e.hom_epic.pull_injective
    rw [← Mor.ker_seq, eq, iso.monic.ker_seq, e.hom_monic.pull_push,
      (tRight_scales _).exact.sub_ker]
    rfl

/-- The ordinary slot predicate in the record (positive orientation). -/
abbrev ordinary : Rank P m z :=
  fun i => (m i).plan (word P m z i)

/-- Passive issuance is the quotient prescribed by the ordinary predicate:
the kernel is its negative (extended by ribbon and auxiliary).
This is `imprint` with auxiliary and launch taken into account. -/
theorem quotient (i : I) (q : P.seat.tailor.Quotes W.shop (m i))
    (stock : z.bag i ⊆ (m i).tray.kit.tokens)
    (plain : (z.bag i).Plain) :
    (issue P m z i).Epic ∧
    (issue P m z i).ker = (model P).cut (tape P m z (ordinary P m z) i) := by
  have release := (q.bill stock plain).1
  exact quotient_spec (model P) _ _ _ release.split
    (shot P m z i).launch_isIso (P.seat.dress.imprint release)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
