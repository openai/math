module

public import OAI.NumberTheory.Langlands.LocInduction

import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.LocalWeil.MapDegree

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Separation
public import OAI.NumberTheory.Langlands.GeoWeightsPurity

import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic

/-!
# Extending split-field trace comparison

Through subquotients and twists. We obtain the full trace identity
on projections at any split place, over each imaginary quadratic
where the coefficient prime splits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands

open Langlands.GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

namespace Selection

variable {v : FinPlace F}

private lemma trace_global :
    WeilTrace ι X P v ↔
      ∀ g : LocalWeil v.Comp, WeilDegree.deg g < 0 →
        (P.locFin v).weilPart.char g =
          ι (X.char (v.loc.galMap (LocalWeil.toGalois _ g))) :=
  Iff.rfl

lemma trace_constituents
    (h : ∀ {Y : FRep (QpBar p) (AbsGal F)}, Y.Simple → Y.IsSubquotient X →
      ∃ P : Param (ZF K e), Satake ι Y P ∧ WeilTrace ι Y P v) :
    ∃ P : Param (ZF K e), Satake ι X P ∧ WeilTrace ι X P v := by
  induction X using FRep.ses_induction with
  | zero X hx =>
    have he := X.iso_zero_iff.mpr hx
    refine ⟨0, (Satake.zero ..).of_iso he, trace_global.mpr (fun g hg => ?_)⟩
    simp [he.char]
  | step X Y Z hs hx ih =>
    obtain ⟨P, hp, hv⟩ := h hx hs.isSubquotient_left
    obtain ⟨Q, hq, hv'⟩ := ih (fun hw hw' => h hw (hw'.trans hs.isSubquotient_right))
    refine ⟨_, (hp.prod hq).of_char (by rw [hs.char, FRep.char_prod]),
      trace_global.mpr (fun g hg => ?_)⟩
    simp [trace_global.mp hv g hg, trace_global.mp hv' g hg, hs.char]

variable [PeriodRings] {w : ℤ}

lemma At.of_full [SatakeAPI K] [LiftAPI K] [GeoAPI]
    (hf : Full K e ι w)
    (h : ∀ {X}, Good ι w X → X.Simple → WeilTrace ι X (aut K e ι X) v) :
    At K e ι w v := by
  intro X P hX
  obtain ⟨Q, hq, hv⟩ := trace_constituents (X := X) (fun hs hy => by
    have g := hX.geom.of_subquotient hy
    have gy : Good ι w _ := ⟨hs.semisimple, g, hX.wt.of_isSubquotient hy⟩
    exact ⟨_, (hf gy).satake, h gy hs⟩)
  rwa [(hf.test hX).sat.right_unique hq]

lemma At.twist [AdjAPI K] [TensorSS] [GeoAPI]
    (h : At K e ι 0 v) (hy : LineMatch ι Y (Q : Param (ZF K e)) (-w))
    (hv : v.p.val ≠ p) :
    At K e ι w v := by
  intro X P hX
  have ht := hX.tensor hy.test
  rw [neg_add_cancel] at ht
  rw [trace_global]
  intro g hg
  apply mul_left_cancel₀ (a := ι (Y.char (v.loc.galMap (LocalWeil.toGalois _ g))))
  · simp [(FRep.iso_line hy.dim).char]
    exact ((Group.isUnit _).map Y.det).ne_zero
  · simpa [trace_global.mp (hy.weilTrace v hv) g hg] using trace_global.mp (h ht) g hg

variable [SatakeAPI K] [LiftAPI K] [GeoAPI]

lemma at_imag [WeakBase K] [SplitTrace K] [AdjAPI K] [TensorSS] [Lines K]
    (hF : ImagSplit F p) (hs : ImagSplit F v.p.val) (hv : v.p.val ≠ p) :
    At K e ι w v := by
  obtain ⟨_, _, hy⟩ := Lines.imag (K := K) e ι hF.1 (-w)
  refine At.twist ?_ hy hv
  exact At.of_full (fun hX => WeakBase.imag K e ι hF.1 hX.geom)
    (fun hX hx => SplitTrace.spec e hF hx hX.geom hX.wt hs hv)

lemma away_of_at [Weak K] [GeoWeightPurity]
    (h : ∀ w, At K e ι w v) (hg : X.Geometric) : WeilTrace ι X (aut K e ι X) v := by
  obtain ⟨P, hp, hv⟩ := trace_constituents (K := K) (e := e) (v := v) (ι := ι) (X := X)
    (fun hs hy => by
      have gy := hg.of_subquotient hy
      obtain ⟨w, hw⟩ := gy.simple_weight hs ι
      have hf : Full K e ι w := fun h => Weak.lift K e ι h.geom
      obtain ⟨P, ht⟩ := hf.exists_test ⟨hs.semisimple, gy, hw⟩
      exact ⟨P, ht.sat, h w (ht.projected hf.pairLaw)⟩)
  rw [hp.aut_eq]
  exact hv

end Selection

open Langlands.LocalMaps Langlands.LocalWeil Langlands.WeilDegree

variable {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}

class SplitLoc : Prop where
  degree {F : Type} [Field F] [NumberField F] (f : ℚ →+* F) (b : LocalMaps f)
    (v : FinPlace ℚ) (w : FinFiber f v) :
    ImagSplit F v.p.val → (b.finite v w).base.degree = 1

lemma weilTrace_of_res [LocMackey K]
    (a : MotionArc K e e') (b : LocalMaps a.f.base)
    (u : FinPlace E) (h : WeilTrace ι (X.galRes a.f) (P.comp a.map) u)
    (hd : (b.finite (u.restrict a.f.base) ⟨u, rfl⟩).base.degree = 1) :
    WeilTrace ι X P (u.restrict a.f.base) := by
  let v := u.restrict a.f.base
  let w : FinFiber a.f.base v := ⟨u, rfl⟩
  have hl : (P.comp a.map).locFin u = (P.locFin v).comp (b.mapFin v w) :=
    congrArg (fun R => R.finite u) (P.locFamily_arc a b)
  have hr : ((X.galRes a.f).loc u).Iso ((X.loc v).galRes (b.finite v w)) :=
    X.galRes_iso_of_square _ _ _ _ (RingHom.ext (fun x => (b.comm_fin v w x).symm))
  intro g hg
  have hs : g ∈ (map _ (b.cont_fin v w)).toMonoidHom.range := by
    rw [Subgroup.index_eq_one.mp ((index_map _ (b.cont_fin v w)).trans hd)]
    exact trivial
  obtain ⟨x, hx⟩ := hs
  change map _ (b.cont_fin v w) x = g at hx
  subst g
  have he := h x (by
    simpa using ((compatible_map _ (b.cont_fin v w)).deg_pos x⁻¹).mp (by simpa using hg))
  rw [hl, mapFin, weilFin, Param.weilPart_comp _ _ (compatible_map _ _),
    Param.char_comp, hr.char] at he
  rw [toGalois_map]
  exact he

namespace Selection

variable [PeriodRings] [SplitLoc] [LocMackey K]
  [GeoAPI] [IndGeomAPI] [IndFrobAPI] [SatakeAPI K] [LiftAPI K]
  [AdjAPI K] [TensorSS] [WeakBase K] [SplitTrace K] [Lines K]

variable (K ι) in
lemma at_rat (e : ClosureHom ℚ F) (w : ℤ) (v : FinPlace ℚ)
    (hF : ImagSplit F p) (hs : ImagSplit F v.p.val) (hv : v.p.val ≠ p) :
    At K (.id ℚ) ι w v := by
  obtain ⟨a, _⟩ := MotionArc.exists_arc K (.id ℚ) e e
  obtain ⟨u, rfl⟩ := FinPlace.restrict_surjective a.f.base v
  obtain ⟨b⟩ := LocalMaps.nonempty a.f.base
  intro X P hX
  refine weilTrace_of_res a b u ?_ (SplitLoc.degree _ _ _ _ hs)
  rw [FinPlace.p_restrict] at hv
  have hs' : ImagSplit F u.p.val :=
    (congrArg (fun q : Nat.Primes => @ImagSplit F _ _ q.val ⟨q.property⟩)
      (u.p_restrict a.f.base)).mp hs
  exact at_imag hF hs' hv (hX.res a)

end Selection
end OAI.NumberTheory.Langlands.GaloisReciprocity
