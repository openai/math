module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.Optic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition

/-!
# Building and linking fresh cards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Vertical Tower
variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
  {S S' : Scope B.R.N} {R R' : Arith} {P : S.Paint R} {P' : S'.Paint R'}

variable (D : Rig A) {X : B.R.N}

def extra (e : I ↪ J) : Option I ↪ Option J :=
  ⟨Option.map e, Option.map_injective e.injective⟩

omit [Serre.Available] [Finite I] [Finite J] in
theorem extra_maps {e : I ↪ J} (he : e x = y) : extra e (some x) = some y :=
  congrArg some he

omit [Serre.Available] [Finite I] [Finite J] in
theorem extra_hatch (e : I ↪ J) (he : e x = y) :
    (hatch x).trans (extra e) = e.trans (hatch y) := by
  subst y
  ext1 i
  change extra e (hatch x i) = hatch (e x) (e i)
  by_cases h : i = x
  · rw [h, hatch_x, hatch_x]; rfl
  · rw [hatch_of_ne h, hatch_of_ne (e.injective.ne h)]; rfl

/-- Negative line input at the new axis, of degree -m.
Compatible for varying old axes. -/
structure Blind (m : ℝ) where
  u {I : Type} [Finite I] (x : I) : (D.scene (some x)).R.UnitForm
  clean {I : Type} [Finite I] (x : I) : Clean (D.fresh x).toMap (u x) m
  ideal {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {e : I ↪ J} (he : e x = y) :
    MapsIdeal (u x) (u y) (D.raise _ (extra_maps he)).c
  radial {I : Type} [Finite I] (x : I) (X : B.R.N) :
    let s := (D.scene (some x)).seat
    (((D.cohom (some x)).H0 m).map ((red (u x)).app (s.i (s.wire X)))).IsIso →
    (((D.cohom (some x)).rad0 prime 0 m).app (reduce (u x) (s.i (s.wire X)))).Monic

def Ready : Prop := ∀ m : ℝ, 0 < m → Nonempty (D.Blind m)

namespace Aim
variable [T.ProductLaws] [A.Unit] {D} (a : D.Aim x P) {m : ℝ}

include a in
theorem mass (hm : 0 < m) : S.sys.mass ((tape A).T hm) = m := by
  rw [a.lens.mass_eq, T.mass_prod]
  have h := A.tapeValid.rank hm.le
  rw [A.mult, one_mul] at h
  exact h

abbrev card (b : D.Blind m) (hm : 0 < m) : Card P (tape A) prime m where
  toSite := a.plus
  pos := hm
  mass := a.mass hm
  u := b.u x
  clean := {
    nonpos := (b.clean x).nonpos
    depth := (b.clean x).depth
    dry V _ := by
      have := map_tors a.map.toMap V
      exact (b.clean x).dry (a.map.c V) }
  radial := b.radial x
  send := a.send
  clear := a.clear

omit [T.ProductLaws] [A.Unit] in
theorem plus_see (p : S.Cut X) :
    (D.scene (some x)).see (a.plus.F.cut (P.chip p)) =
      T.reindex (add I) (a.lens p) := by
  erw [a.map.toBasedAddMap.seq_cut (D.fresh x).toBasedAddMap,
    D.see (add I) (x := x) rfl, a.cut]

/-- Adding old axes gives comparison, if the paint changes compatibly
and the source paint has rigidity (as at the unary site). -/
theorem linked [BasedUniqueAPI] (a' : D.Aim y P')
    (gen : P.F.FormGenerates false) (full : P.emb.Surjective)
    (f : BasedTMap P.F P'.F) (j : S.Shift S')
    (e : I ↪ J) (he : e x = y)
    (carry : ∀ ⦃Y⦄ (p : S.Cut Y), f.cut (P.chip p) = P'.chip (j.cut p))
    (pose : ∀ ⦃Y⦄ (p : S.Cut Y), a'.lens (j.cut p) = T.reindex e (a.lens p))
    (b : D.Blind m) (hm : 0 < m) :
    Nonempty ((a.card b hm).Link (a'.card b hm) f j) := by
  let h := (D.raise _ (extra_maps he)).toBasedTMap
  obtain ⟨i⟩ : Nonempty ((a.plus.F.toBasedTMap.seq h).Iso (f.seq a'.plus.F.toBasedTMap)) := by
    apply (BasedTMap.nonempty_iso_iff _ _ gen (by simp) (by simp)).mpr
    intro Z p
    obtain ⟨q,rfl⟩ := full p
    refine (a.plus.F.toBasedAddMap.seq_cut h.toBasedAddMap (P.chip q)).trans
      (.trans ?_ (f.toBasedAddMap.seq_cut a'.plus.F.toBasedAddMap _).symm)
    rw [carry q]
    apply Screen.see_injective (D.scene (some y)).toScreen
    refine (D.see _ (extra_maps he) _).trans (.trans ?_ (a'.plus_see _).symm)
    rw [a.plus_see, pose, twice, twice]; rfl
  refine ⟨{
    h := h
    e := D.change _ (extra_maps he)
    cmp := (D.compare (D.tracks _ (extra_maps he)) _).some
    χ := i.c.toAI
    comm := i.fits
    ideal := b.ideal he
    sends := ?_
  }⟩
  intro X z
  change a'.send ((D.change _ (extra_maps he)).send z) = j.cut (a.send z)
  apply a'.lens.injective
  apply (T.reindex (hatch y)).injective
  rw [a'.diagonal, D.horizon_change, pose, ← a.diagonal, twice, twice, extra_hatch e he]

end Aim

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig
