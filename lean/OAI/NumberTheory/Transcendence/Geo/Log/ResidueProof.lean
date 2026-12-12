module

public import OAI.NumberTheory.Transcendence.Geo.Log.ResidueSpec
import OAI.NumberTheory.Transcendence.Geo.Log.ResidueSh
import OAI.NumberTheory.Transcendence.Geo.Log.HolBC
import OAI.NumberTheory.Transcendence.Geo.Log.StrictBasis
import OAI.NumberTheory.Transcendence.Geo.An.StalkQuot
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
import OAI.NumberTheory.Transcendence.Geo.An.HolDomain
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Residues for SNC analytical weight

Residue proof route:

* `WeightWords`, `Symbol`: maps from ordinary forms into gr by
  multiplication with a log monomial; these maps jointly generate.
  And for a stratum (axiomatized by `Face`), these symbols kill the
  kernel of ordinary pullback.
* `ResidueInjective`, `ResidueRow`: to check independence of
  different label sets, specialize the log structure to the stratum
  and use contraction. Thus on gr we have residue projections back
  to stratum forms. Establish joint bijectivity.
* `ResidueSh`: the projections are sheaf morphisms, checked on generators.
* Here: verify the axioms, notably the stratum ideal in the holomorphic
  stalk and existence of a splitting. Conclude `ResidueFacts`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.LogResidue

namespace OAI.NumberTheory.Transcendence.Analytic

private lemma holOs_split {A X : Type} [TopologicalSpace X] [Plots X] [CManifold X] {x : X}
    [CommRing A] [Algebra ℂ A] [HolRing A] (f : HolRing.Hom A (HolOs x)) (h : Surjective f) :
    ∃ g : HolRing.Hom (HolOs x) A, RightInverse g f := by
  obtain ⟨e, he⟩ := hasDim_cdim x
  let j := HolOs.pull e (e.holIsoAt he).holAt
  have bj := (e.holIsoAt he).bijective_pull
  choose v hv using fun i => h (j (HolOs.coord (e x) i))
  have vv : HolRing.value ∘ v = e x := by
    refine funext fun i => ?_
    rw [comp_apply, ← f.value_apply, hv, j.value_apply]
    exact HolOs.value_coord _
  have heq : f.comp (HolOs.eval v vv) = j :=
    HolOs.hom_coord_ext (fun i => by rw [HolRing.Hom.comp_apply, HolOs.eval_coord, hv])
  exact ⟨(HolOs.eval v vv).comp (j.inv bj), fun a =>
    (DFunLike.congr_fun heq (j.inv bj a)).trans (j.apply_inv bj a)⟩

end OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X Y : SFT S} [Smooth X.π] [Smooth Y.π] {s : S.pt ℂ}

private lemma free_ord (p : X.pt s) :
    Module.Free (HolOs p) (ord (HolOs p)).Omega := by
  obtain ⟨_, c⟩ := (X.π.smoothAt p.val.support).exists_chart
  have : Smooth ((LogFam.ofSFT S).obj X).π.hom := inferInstanceAs (Smooth X.π)
  let A := (LogFam.Analyzed.ordinary X s).space.pl.A
  let : CommRing (A.stalk p) := A.instCommRing p
  exact Module.Free.of_basis
    (((LogFam.Analyzed.ordinary X s).omegaBC p).bc.basis
      (c.formal.relBasis (Prelog.unitsMap_strict _)))

private lemma quotient_lemma {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (j : A →+* B) (g : C →+* D)
    (i : A →+* C) (k : B →+* D)
    (hj : Function.Surjective j) (hi : Bijective i) (hk : Bijective k)
    (e : ∀ a, k (j a) = g (i a)) :
    Function.Surjective g ∧ RingHom.ker g = (RingHom.ker j).map i := by
  constructor
  · intro d
    obtain ⟨b, rfl⟩ := hk.2 d
    obtain ⟨a, rfl⟩ := hj b
    exact ⟨_, (e a).symm⟩
  have eq : Ideal.comap i (RingHom.ker g) = RingHom.ker j := by
    ext a
    change g (i a) = 0 ↔ j a = 0
    rw [← e]
    exact map_eq_zero_iff _ hk.1
  rw [← eq, Ideal.map_comap_of_surjective i hi.2]

omit [Smooth X.π] [Smooth Y.π] in
private lemma fan_nat (f : Y ⟶ X) (q : Y.pt s) (a) :
    Y.π.anHolOs q (f.hom.anMapOs f.over q a) =
      fan ((anPlotFunctor s).map f) q (X.π.anHolOs (f.pt q) a) := by
  have e := f.hom.anHolOs_naturality (𝟙 S)
    (π := Y.π) (ρ := X.π) (by rw [f.over, Category.comp_id]) (Scheme.pt.pt_id s) q
  have h : (Y.π.anHolOs q).comp (f.hom.anMapOs f.over q) =
      (fan ((anPlotFunctor s).map f) q).comp (X.π.anHolOs (f.pt q)) :=
    e
  have ha := DFunLike.congr_fun h a
  exact (HolRing.Hom.comp_apply ..).symm.trans (ha.trans
    (HolRing.Hom.comp_apply (fan ((anPlotFunctor s).map f) q) (X.π.anHolOs (f.pt q)) a))

private lemma hol_quotient (f : Y ⟶ X) [IsClosedImmersion f.hom] (q : Y.pt s) :
    let g := fan ((anPlotFunctor s).map f) q
    Function.Surjective g ∧ RingHom.ker g.toRingHom =
      (f.hom.ker.stalk (f.pt q).val.support).map ((X.π.anHolMap s).stalk (f.pt q)) := by
  intro g
  let j := f.hom.anMapOs f.over q
  have hs : Function.Surjective (f.hom.mapOs q.val.support) :=
    SurjectiveOnStalks.stalkMap_surjective _ _
  obtain ⟨surj, h⟩ := quotient_lemma j.toRingHom g.toRingHom
    (X.π.anHolOs (f.pt q)).toRingHom (Y.π.anHolOs q).toRingHom
    (f.hom.anMapOs_surjective f.over q hs)
    (X.π.bijective_anHolOs _) (Y.π.bijective_anHolOs _) (fan_nat f q)
  rw [f.hom.anMapOs_ker f.over q hs, ← f.hom.stalk_ker] at h
  exact ⟨surj, h.trans (Ideal.map_map ..)⟩

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.LogFam

variable {S : Scheme.{0}} {ι : Type} {A : LogFam (.units S)} {D : ι → A.X.IdealSheafData}

private def Eqn (A : LogFam (.units S)) (I : A.X.IdealSheafData)
    {x : A.X} (m : A.total.M x) : Prop :=
  I.stalk x = Ideal.span {A.total.α x m}

variable (hl : A.Boundary D) {s : S.pt ℂ} (a : A.Analyzed s)
variable {x : A.X} {p : A.anObj s}

include hl

private lemma eqn_eventually {i : ι} {m : A.log.Raw}
    (h : Eqn A (D i) (m x)) (hm : A.log.RegAt x m) :
    ∀ᶠ y in 𝓝 x, Eqn A (D i) (m y) :=
  ((hl.snc.sncAt x).fgAt i).eventually_eq (Scheme.IdealSheafData.fgAt_span_singleton
    (A.X.regAt_𝒪.mp (PrelogSh.raw_regAt hm))) h

private lemma eqn_unit {I : A.X.IdealSheafData} {m n : A.total.M x}
    (h : Eqn A I m) (k : Eqn A I n) :
    ∃ u, m = (A.total.isLog x).unit u * n := by
  induction hl using Boundary.inductionOn
  exact LogSch.ofDivisors_unit_mul (Eq.trans (Eq.symm h) k)

private lemma eqn_free (z : ι → A.total.M x) (h : ∀ i, Eqn A (D i) (z i)) :
    (A.log.stalk x).IsFreeChart z := by
  induction hl using Boundary.inductionOn with | case _ _ hr =>
    exact LogSch.free_all (hr.sncAt x) z h

private lemma eqn_analytic_unit {I : A.X.IdealSheafData}
    {m n : A.total.M p.val.support} (h : Eqn A I m) (k : Eqn A I n) :
    ∃ u, IsUnit ((a.log.stalk p).α u) ∧
      (a.unit.stalk p).map m = u * (a.unit.stalk p).map n := by
  obtain ⟨u, rfl⟩ := eqn_unit hl h k
  refine ⟨_, ?_, map_mul _ _ _⟩
  erw [(a.unit.stalk p).comm, Prelog.IsLog.α_unit]
  exact u.isUnit.map _

private lemma charts [Finite ι] (z : ∀ x, ι → A.total.M x)
    (hz : ∀ x i, Eqn A (D i) (z x i)) :
    Charts (X := A.anObj s) (P := a.log) (fun p => (a.unit.stalk p).map ∘ z p.val.support) := by
  refine ⟨fun p => (eqn_free hl _ (hz _)).map (a.strict p), fun p => ?_⟩
  choose y hy he using fun i => A.log.sheets.exists_regAt (z p.val.support i)
  refine ⟨fun i => a.unit.rawMap (y i), fun i => a.unit.regAt (hy i), eventually_all.mpr ?_⟩
  intro i
  have g := eqn_eventually hl (i := i) (by rw [he]; exact hz ..) (hy i)
  exact (((A.π.hom.anSupport s).continuous.tendsto p).eventually g).mono
    (fun _ h => eqn_analytic_unit hl a (hz _ i) h)

end OAI.NumberTheory.Transcendence.LogFam

namespace OAI.NumberTheory.Transcendence.SnPair

variable {S : Scheme.{0}} {X : SnPair S}
variable (hl : X.family.Boundary X.D)
variable {z : ∀ x, X.Label → X.family.total.M x}
variable (hz : ∀ x i, (X.D i).stalk x = Ideal.span {X.family.total.α x (z x i)})
variable (s : S.pt ℂ)

private abbrev pl (X : SnPair S) (s : S.pt ℂ) : PrelogSh (HolSheaf (X.bar.pt s)) :=
  (X.analysis s).log

private lemma isLog (X : SnPair S) (s : S.pt ℂ) : (pl X s).IsLog :=
  (X.analysis s).isLog

variable (z) in
private def za (p : X.bar.pt s) : X.Label → ((pl X s).stalk p).M := by
  let A := HolSheaf (X.family.anObj s)
  letI : CommRing (A.stalk p) := A.instCommRing p
  exact ((X.analysis s).unit.stalk p).map ∘ z p.val.support

include hz

private lemma stalk_map_D (p : X.bar.pt s) (j) :
    ((X.D j).stalk p.val.support).map ((X.bar.π.anHolMap s).stalk p) =
      Ideal.span {((pl X s).stalk p).α (za z s p j)} := by
  let f : X.bar.X.Os p.val.support →+* HolOs p := (X.bar.π.anHolMap s).stalk p
  change ((X.D j).stalk p.val.support).map f = _
  rw [hz, Ideal.map_span, Set.image_singleton, za]
  apply congrArg (fun a : HolOs p => Ideal.span {a})
  let A := HolSheaf (X.family.anObj s)
  let : CommRing (A.stalk p) := A.instCommRing p
  exact (((X.analysis s).unit.stalk p).comm (z p.val.support j)).symm

variable {m : ℤ}

private lemma stalk_map_stratum (t : X.StratumIndex m) (p : X.bar.pt s) :
    ((X.stratumMap t.val).hom.ker.stalk p.val.support).map ((X.bar.π.anHolMap s).stalk p) =
      labelIdeal (za z s p) t := by
  let f : X.bar.X.Os p.val.support →+* HolOs p := (X.bar.π.anHolMap s).stalk p
  change ((X.stratumMap t.val).hom.ker.stalk p.val.support).map f = _
  rw [ker_stratumMap, stratumIdeal, Scheme.IdealSheafData.stalk_iSup, Ideal.map_iSup]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    erw [stalk_map_D hz, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨j.val, j.property, rfl⟩
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    apply Ideal.mem_iSup_of_mem ⟨j, hj⟩
    erw [stalk_map_D hz s p j]
    exact Ideal.mem_span_singleton_self _

private lemma face (t : X.StratumIndex m) (q : (X.stratum t.val).pt s) :
    Face (za z s ((X.stratumMap t.val).pt q)) t
      (fan ((SFT.anPlotFunctor s).map (X.stratumMap t.val)) q) := by
  obtain ⟨surj, ker⟩ := SFT.hol_quotient (X.stratumMap t.val) q
  exact ⟨ker.trans (stalk_map_stratum hz s t _), holOs_split (x := q) _ surj,
    inferInstanceAs (IsDomain (HolOs q)), SFT.free_ord q⟩

include hl

attribute [local irreducible] Diff.hol Diff.cdga

private lemma targets :
    Targets (X := X.bar.π.anPlot s) (P := pl X s) (za z s)
      (fun t : X.StratumIndex m => (SFT.anPlotFunctor s).map (X.stratumMap t.val)) where
  charts := LogFam.charts hl (X.analysis s) z hz
  face := face hz s
  inj t := ((X.stratumMap t.val).isClosedEmbedding_pt s).injective
  dead p r hr := by
    have : ¬ r.val ⊆ X.active p.val.support := by
      rw [← mem_range_stratumMap, ← SFT.Hom.mem_range_analytic_pt]
      exact hr
    obtain ⟨j, hj, hn⟩ := Finset.not_subset.mp this
    rw [mem_active, Scheme.IdealSheafData.mem_support_iff_stalk_ne_top, not_ne_iff] at hn
    refine ⟨j, hj, ?_⟩
    rw [← Ideal.span_singleton_eq_top, ← stalk_map_D hz, hn]
    exact Ideal.map_top (show X.bar.X.Os p.val.support →+* HolOs p from
      (X.bar.π.anHolMap s).stalk p)

private lemma proof : ∃ u : X.ResidueTuple s m, IsResidue u := by
  have h := targets (m := m) hl hz s
  refine ⟨h.map (isLog X s), fun _ _ => rfl, h.partition _, ?_⟩
  rintro t q _ rfl r z' hz' c D a E x hx
  refine Row.normalized (h.row (isLog X s) t q) r (a.map ∘ z') ?_ c
    ⟨x, D.weight_mem x.property⟩ hx
  exact tag_congr _ _ _ _ (fun i hi => LogFam.eqn_analytic_unit hl (X.analysis s)
    (hz _ i) (hz' i hi))

omit hl hz

public theorem assemblyStepResidue [LogSch.DivisorFacts] : ResidueFacts where
  exists_isResidue X s m := by
    choose z hz using X.boundary.exists_generator
    exact proof X.boundary hz s

end OAI.NumberTheory.Transcendence.SnPair
