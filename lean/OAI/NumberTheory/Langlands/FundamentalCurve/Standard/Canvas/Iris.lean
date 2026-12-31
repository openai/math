module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Timetable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.TokenCard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Change
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# A geometric fiber functor through all right stages

Supplement on actual geometric-point realization of our marking/pointing
of finite covers and group-valued torsors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Iris

open Shape Sites CategoryTheory

variable {k : Type} [Field k] (C : Canvas k) {S T U : Cof}

abbrev node (S : Cof) : Timed := ⟨right S⟩

abbrev link (h : S ≤ T) : node S ⟶ node T := ⟨⟨h⟩,1⟩

theorem link_comp (h : S ≤ T) (g : T ≤ U) :
    link h ≫ link g = link (h.trans g) :=
  Groups.Arr.ext rfl (one_mul _)

abbrev base (Ω : Type) [Field Ω] [Algebra k Ω] : Aff k :=
  Opposite.op (CommAlgCat.of k Ω)

abbrev atTest {b : Aff k} (x : (C.span.obj (node S)).Obj b) :
    (C.span.obj (node S)).Test :=
  ⟨_,x⟩

/-- A geometric test through all deletion stages. -/
structure Eye where
  Ω : Type
  [field : Field Ω]
  [algebra : Algebra k Ω]
  [acl : IsAlgClosed Ω]
  obj (S : Cof) : (C.span.obj (node S)).Obj (base Ω)
  arrow {S T : Cof} (h : S ≤ T) :
    atTest C (obj T) ⟶ (C.span.map (link h)).obj (atTest C (obj S))
  base_arrow {S T : Cof} (h : S ≤ T) : baseMap (arrow h) = 𝟙 _
  iso_arrow {S T : Cof} (h : S ≤ T) : IsIso (arrow h)
  unit_arrow (S : Cof) : arrow (le_refl S) ≫ C.span.unit _ = 𝟙 _
  arrow_comp {S T U : Cof} (h : S ≤ T) (g : T ≤ U) :
    arrow g ≫ (C.span.map (link g)).map (arrow h) =
      arrow (h.trans g) ≫ C.span.mult _ _ (link_comp h g) _

attribute [instance] Eye.field Eye.algebra Eye.acl

section Construction

-- Use also a stage retaining no primes. We just need its chart point and
-- the ordinary compositor for its outgoing comparisons.
private abbrev seed := C.X.stage ∅
private abbrev tr := Record.transport k C.pool.κ

private abbrev out (S : Cof) :=
  (C.X.move (Set.empty_subset S.val) 1).recordMap

private theorem compose (h : S ≤ T) : Record.Chart.Comp (out C S)
    (C.system.map ((vertical C.K).lift (link h))) (out C T) := by
  have e := Shadow.Stage.recordMap_comp
    (C.X.move (Set.empty_subset S.val) 1) (C.X.move (T := T.val) h 1)
  rw [StageData.move_mul, one_mul] at e
  exact e

set_option backward.isDefEq.respectTransparency.types false in
private theorem generate (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (x : (seed C).stack.Obj (base Ω)) : Nonempty (Eye C) := by
  let a : (seed C).stack.Test := ⟨_,x⟩
  exact ⟨{
    Ω := Ω
    obj S := ((tr C).push (out C S)).data a
    arrow h := (tr C).compositor (compose C h) a
    base_arrow h := (tr C).base_compositor (compose C h) a
    iso_arrow h := inferInstanceAs (IsIso ((tr C).compositor (compose C h) a))
    unit_arrow S := (tr C).unit_right (C.system.map_id _) (compose C (le_refl S)) a
    arrow_comp h g :=
      (congrArg ((tr C).compositor (compose C g) a ≫ ·)
        (Overlay.run_incl C.deck (link g) ((tr C).compositor (compose C h) a))).trans
          ((tr C).assoc (compose C h)
            (C.system.comp_of_eq (Overlay.upstairs (link_comp h g)))
            (compose C g) (compose C (h.trans g)) a)
  }⟩

theorem eye_exists {L : C.Card} (u : L.label.Universal) : Nonempty (Eye C) := by
  obtain ⟨y,⟨p⟩⟩ := (u ⟨left⟩).hasTest
  have : Nontrivial (C.stage left).Chart :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨locMap (C.reaches y).some p⟩
  have : Nontrivial C.d.R := (C.injective left).nontrivial
  obtain ⟨q⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr
    (C.X.read ∅).toRingHom.domain_nontrivial
  let K := q.asIdeal.ResidueField
  let f : (seed C).Chart →+* AlgebraicClosure K :=
    (algebraMap K _).comp (algebraMap _ K)
  let : Algebra k (AlgebraicClosure K) := (f.comp (algebraMap k _)).toAlgebra
  let g : (seed C).Chart →ₐ[k] AlgebraicClosure K := ⟨f,fun _ => rfl⟩
  let b : base (AlgebraicClosure K) ⟶ (seed C).origin.base :=
    (CommAlgCat.ofHom g).op
  obtain ⟨a,-⟩ := IsPrest.hasLift (seed C).origin b
  exact generate C (AlgebraicClosure K) a

end Construction

namespace Eye

variable {C} (e : Eye C) (L : C.Card)

abbrev test (S : Cof) := atTest C (e.obj S)
abbrev x : (base (k := k) e.Ω).space := ⟨⊥,Ideal.isPrime_bot (α := e.Ω)⟩

abbrev pump (h : S ≤ T) : C.GroupAt S →ₜ* C.GroupAt T :=
  L.label.forward (link h)

abbrev trans (h : S ≤ T) : C.GroupAt T :=
  (L.label.T (node T)).trans (e.arrow h) e.x

abbrev gauge (h : S ≤ T) : C.GroupAt T :=
  (L.label.gauge (link h)).val (e.test S) e.x

/-- The forward map on fibers of the universal torsors, in coordinates.
By the label gauge and restriction along the Eye arrow. -/
def give (h : S ≤ T) (a : C.GroupAt S) :=
  e.trans L h * (e.gauge L h * pump L h a)

theorem continuous_give (h : S ≤ T) : Continuous (e.give L h) :=
  continuous_const.mul (continuous_const.mul (pump L h).continuous)

theorem loc (h : S ≤ T) : locMap (e.arrow h) e.x = e.x :=
  @Subsingleton.elim (PrimeSpectrum e.Ω) _ _ _

theorem give_id (a : C.GroupAt S) : e.give L (le_refl S) a = a := by
  unfold give trans gauge pump
  have h := (L.label.T (node S)).trans_comp (e.arrow (le_refl S)) (C.span.unit _) e.x
  rw [e.loc, e.unit_arrow, TransLaw.trans_id] at h
  erw [L.label.forward_id, L.label.gauge_id, ← mul_assoc, ← h]
  exact one_mul _

theorem give_comp (h : S ≤ T) (g : T ≤ U) (a : C.GroupAt S) :
    e.give L g (e.give L h a) = e.give L (h.trans g) a := by
  have tc := congrArg (fun z => (L.label.T (node U)).trans z e.x) (e.arrow_comp h g)
  dsimp only at tc
  rw [TransLaw.trans_comp, TransLaw.trans_comp, e.loc, e.loc] at tc
  have nat := L.label.gauge_natural (link g) (e.arrow h) e.x
  rw [e.loc] at nat
  have pump_eq := L.label.forward_comp (link h) (link g) a
  rw [link_comp] at pump_eq
  unfold give trans gauge pump
  erw [map_mul, map_mul, pump_eq, L.label.gauge_comp _ _ (link_comp h g)]
  erw [← mul_assoc _ (L.label.forward (link g) _), nat, mul_assoc,
    ← mul_assoc, tc]
  simp only [mul_assoc]

/-- Compatible frames on this geometric fiber at all stages. -/
structure Focus where
  val (S : Cof) : C.GroupAt S
  give {S T : Cof} (h : S ≤ T) : e.give L h (val S) = val T

/-- Choose compatible frames. -/
theorem focus : Nonempty (e.Focus L) := by
  classical
  let F (S) := ⋂ (T : Cof) (h : S ≤ T), {b : ∀ U, C.GroupAt U | e.give L h (b S) = b T}
  have cl S : IsClosed (F S) := isClosed_iInter (fun T => isClosed_iInter (fun h =>
    isClosed_eq ((e.continuous_give L h).comp (continuous_apply S)) (continuous_apply T)))
  have mono : Monotone F := by
    intro S T h b hb
    simp only [F, Set.mem_iInter, Set.mem_ofPred_eq] at hb ⊢
    intro U g
    rw [← hb T h, e.give_comp, hb]
  have ne S : (F S).Nonempty := by
    refine ⟨fun T => if h : S ≤ T then e.give L h 1 else 1, ?_⟩
    simp only [F, Set.mem_iInter, Set.mem_ofPred_eq, dite_eq_left (le_refl S), e.give_id]
    intro T h
    rw [dite_eq_left h]
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    (fun S T => ⟨S.inter T, mono Set.inter_subset_left, mono Set.inter_subset_right⟩)
    ne (fun S => (cl S).isCompact) cl
  simp only [F, Set.mem_iInter, Set.mem_ofPred_eq] at hb
  exact ⟨⟨b,fun {_ _} => hb _ _⟩⟩

namespace Focus

variable {e L} (p : e.Focus L)

/-- Ambiguity at a fixed geometric-point family is by a single element
of K. -/
theorem ratio (q : e.Focus L) : ∃ a : C.K, ∀ S, q.val S = p.val S * C.proj S a := by
  have mem : (fun S => (p.val S)⁻¹ * q.val S) ∈ Set.range C.D.circles.into := by
    rw [Circles.into_range]
    intro S T h
    change pump L (S := S) (T := T) h _ = _
    rw [← p.give h, ← q.give h]
    simp only [map_mul, map_inv, Eye.give, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  obtain ⟨a,ha⟩ := mem
  exact ⟨a,fun S => (eq_inv_mul_iff_mul_eq.mp (congrFun ha S)).symm⟩

variable {I J : Type}

/-- Label the fiber of an associated finite cover by its given underlying set:
label i assigned to point `mark i` in geometric-frame coordinates.
Here and below the fiber in frames is again the underlying sheet set,
as the spectrum of the base is singleton. -/
def mark (S : Cof) (σ : Sheeting (C.GroupAt S) I) : Shuffle I :=
  σ (p.val S)

/-- The geometric fiber realizes the forgetful functor up to this isomorphism. -/
theorem natural {σ : Sheeting (C.GroupAt S) I} {τ : Sheeting (C.GroupAt S) J}
    {f : I → J} (h : SheetEquivariance σ τ f) (i) :
    (h.sheet (L.label.T (node S))).val (e.test S) e.x (p.mark S σ i) =
      p.mark S τ (f i) :=
  h (p.val S) i

/-- The usual gauge taking geometric pullback to be inflation
matches these markings. More precisely from inflated frames to
geometric pulled frames over `e.test S` by the gauge,
then transport back along `e.arrow h`. -/
theorem compatible (h : S ≤ T) (σ : Sheeting (C.GroupAt T) I) (i) :
    ((L.label.T (node T)).push σ).trans (e.arrow h) e.x
        ((L.label.sheet (link h) σ).val (e.test S) e.x
          (p.mark S (σ.comp (pump L h)) i)) =
      p.mark T σ i := by
  change σ (e.trans L h) (σ (e.gauge L h) (σ (pump L h (p.val S)) i)) = σ (p.val T) i
  rw [← p.give h, Eye.give, map_mul, map_mul, Shuffle.mul_apply, Shuffle.mul_apply]

variable {H : Type} [Group H] [TopologicalSpace H]

abbrev target (L : C.Card) (h : S ≤ T) (σ : C.GroupAt T →ₜ* H) :=
  ((L.label.T (node T)).push σ).pull (C.span.map (link h))

/-- The chosen comparison: deletion on the stage groups up to composition
with σ, and the pushed gauge on universal torsors. -/
def shot (L : C.Card) (h : S ≤ T) (σ : C.GroupAt T →ₜ* H) :
    (L.label.T (node S)).Map (target L h σ) where
  phi := σ.comp (pump L h)
  val := ((L.label.gauge (link h)).push σ).val
  natural := ((L.label.gauge (link h)).push σ).natural

open TopologicalSpace

/-- It is characterized by matching the marked points (after restriction
along the Eye arrow). Applies to the universal torsors themselves (σ identity),
and also to finite sheet actions (map to permutation torsor; gauge determined
by matching the labeled fibers). -/
theorem aimed [IsTopologicalGroup H] [MetrizableSpace H]
    (u : L.label.Universal) (h : S ≤ T) (σ : C.GroupAt T →ₜ* H)
    (a : (L.label.T (node S)).Map (target L h σ)) :
    ((L.label.T (node T)).push σ).trans (e.arrow h) e.x *
        (a.val (e.test S) e.x * a.phi (p.val S)) =
      σ (p.val T) ↔ a = shot L h σ := by
  rw [← p.give h, Eye.give, map_mul, map_mul]
  let b := shot L h σ
  change σ (e.trans L h) * _ =
    σ (e.trans L h) * (b.val (e.test S) e.x * b.phi (p.val S)) ↔ a = b
  rw [mul_right_inj]
  refine ⟨?_, fun e => by rw [e]⟩
  obtain ⟨c,rfl,-⟩ := (u (node S)).translate b a
  intro w
  change b.val (e.test S) e.x * c * (c⁻¹ * b.phi (p.val S) * c) = _ at w
  have hc : c = 1 := by simpa [mul_assoc] using w
  apply (u (node S)).map_ext _ _ (X := e.test S) e.x
  change b.val (e.test S) e.x * c = _
  rw [hc,mul_one]

/-- Change compatible frames by a single group element. -/
def shift (x : C.K) : e.Focus L where
  val S := p.val S * C.proj S x
  give h := by
    rw [← p.give h]
    simp only [Eye.give, map_mul, mul_assoc]
    rfl

/-- The only ambiguity from a stage-exact pointed field identification
is also subsumed by choice of compatible frames at our geometric test.

The left side is the geometric fiber action prescribed by b (in p-coordinates)
and the right side is the canonical Census reading in (another set of)
marked coordinates. -/
theorem realize [GalCompact C.K] (r : RamRigidity) (c : C.Census) (b : C.Timetable) :
    ∃ q : e.Focus L, ∀ ⦃S I⦄ [Finite I] (σ : Sheeting (C.GroupAt S) I) τ,
      C.Services σ τ → ∀ g,
      p.mark S σ * b.read σ g * (p.mark S σ)⁻¹ =
      q.mark S σ * τ g * (q.mark S σ)⁻¹ := by
  obtain ⟨a,ha⟩ := c.timetable
  obtain ⟨u,hu⟩ := b.unique a r
  obtain ⟨x,rfl⟩ := GalCompact.gal_surjective C.K u
  refine ⟨p.shift x, ?_⟩
  intro S I _ σ τ service g
  rw [hu,(c.read σ).unique (ha σ) service,map_mul,map_mul,map_inv,← service]
  change _ = σ (_ * _) * _ * (σ (_ * _))⁻¹
  rw [map_mul,mul_inv_rev]
  simp only [mul_assoc, mark]
  rfl

end Focus
end Eye
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Iris
