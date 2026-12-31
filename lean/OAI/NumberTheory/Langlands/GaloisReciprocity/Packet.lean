module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.WeilSatake
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
public import OAI.NumberTheory.Langlands.PlacesRestrict

import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.FRep.Char

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Testing induction on Weil traces

An induced trace is a finite sum of traces on corresponding Weil
test elements upstairs. Both theories have this formula with
*the same* test elements. We state exactly what we will use,
including that for any particular element we wish to test upstairs
we can arrange for it to occur in such a sum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Extensions

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}
  {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}

open WeilDegree

/-- A probe for testing a Weil trace. -/
structure WeilProbe (F : Type) [Field F] [NumberField F] where
  place : FinPlace F
  g : LocalWeil place.Comp
  hg : deg g < 0

namespace WeilProbe

variable (x : WeilProbe F) (ι X P)

def depth := (-deg x.g).toNat

lemma depth_pos : 0 < x.depth := by unfold depth; have := x.hg; omega

lemma neg_depth : deg x.g = -(x.depth : ℤ) := by unfold depth; have := x.hg; omega

def gal : AbsGal F :=
  x.place.loc.galMap (LocalWeil.toGalois _ x.g)

def paramTrace : ℂ :=
  (P.locFin x.place).weilPart.char x.g

def gap : ℂ :=
  x.paramTrace P - ι (X.char x.gal)

end WeilProbe

lemma WeilTrace.gap {x : WeilProbe F} (h : WeilTrace ι X P x.place) :
    x.gap ι X P = 0 := sub_eq_zero.mpr (h _ x.hg)

namespace WeilProbe

lemma gal_trace_unram (x : WeilProbe F) (hX : (X.loc x.place).Unramified) :
    X.char x.gal = (X.gFrobRoots x.place).powerSum x.depth :=
  (unram_left hX _ _ x.neg_depth).symm

lemma param_trace_unram [InflateRule] (x : WeilProbe F) (hP : (P.locFin x.place).Unramified) :
    x.paramTrace P = (P.gFrobRoots x.place).powerSum x.depth :=
  (unram_right hP _ _ x.neg_depth).symm

lemma gap_twist {x : WeilProbe F} (h : WeilTrace ι Y Q x.place) :
    x.gap ι (X.tensor Y) (P * Q) = x.gap ι X P * ι (Y.char x.gal) := by
  have h' := sub_eq_zero.mp h.gap
  simp [gap, paramTrace, sub_mul]
  exact Or.inl h'

end WeilProbe

structure WeilPacket (a : MotionArc K e' e) (y : WeilProbe E) where
  ι : Type
  [fin : Fintype ι]
  x : ι → WeilProbe F
  over i : (x i).place.restrict a.f.base = y.place
  depth i j : (x i).place = (x j).place → (x i).depth = (x j).depth
  param_trace (P : Param (ZF K e)) :
    y.paramTrace (P.ind a.map) = ∑ i, (x i).paramTrace P
  gal_trace {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F)) :
    (X.galInd a.f).char y.gal = ∑ i, X.char (x i).gal

attribute [instance] WeilPacket.fin

variable (K) in
class PacketRule : Prop where
  exist {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {e : ClosureHom ℚ F} {e' : ClosureHom ℚ E}
    (a : MotionArc K e' e) (y : WeilProbe E) : Nonempty (WeilPacket a y)
  cover {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {e : ClosureHom ℚ F} {e' : ClosureHom ℚ E}
    (a : MotionArc K e' e) (x : WeilProbe F) :
    ∃ (y : WeilProbe E) (t : WeilPacket a y) (i : t.ι), t.x i = x
  res {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {e : ClosureHom ℚ F} {e' : ClosureHom ℚ E} {p : ℕ} [Fact p.Prime]
    {ι : QpBar p ≃+* ℂ} {X : _} {P : _}
    (a : MotionArc K e e') (v : FinPlace E) :
    WeilTrace ι X P (v.restrict a.f.base) →
      WeilTrace ι (X.galRes a.f) (P.comp a.map) v

namespace WeilPacket

variable {a : MotionArc K e' e} {y : WeilProbe E}

lemma gap_ind (t : WeilPacket a y) :
    y.gap ι (X.galInd a.f) (P.ind a.map) = ∑ i, (t.x i).gap ι X P := by
  simp only [WeilProbe.gap, t.param_trace, t.gal_trace, Finset.sum_sub_distrib, map_sum]

lemma sum_gap (t : WeilPacket a y)
    (h : WeilTrace ι (X.galInd a.f) (P.ind a.map) y.place) :
    ∑ i, (t.x i).gap ι X P = 0 := by rw [← t.gap_ind, h.gap]

/-- The trace-difference identity tested against a twist. -/
lemma sum_twist (t : WeilPacket a y)
    (hY : ∀ w : FinPlace F, w.restrict a.f.base = y.place → WeilTrace ι Y Q w)
    (h : WeilTrace ι ((X.tensor Y).galInd a.f) ((P * Q).ind a.map) y.place) :
    ∑ i, (t.x i).gap ι X P * ι (Y.char (t.x i).gal) = 0 := by
  refine (Finset.sum_congr rfl ?_).trans (t.sum_gap h)
  exact fun i _ => (WeilProbe.gap_twist (hY _ (t.over i))).symm

end WeilPacket

lemma WeilTrace.ind [PacketRule K] (a : MotionArc K e' e) (v : FinPlace E)
    (h : ∀ w : FinPlace F, w.restrict a.f.base = v → WeilTrace ι X P w) :
    WeilTrace ι (X.galInd a.f) (P.ind a.map) v := by
  intro g hg
  let y : WeilProbe E := ⟨v, g, hg⟩
  obtain ⟨t⟩ := PacketRule.exist a y
  suffices y.gap ι (X.galInd a.f) (P.ind a.map) = 0 from sub_eq_zero.mp this
  rw [t.gap_ind]
  exact Finset.sum_eq_zero (fun i _ => (h _ (t.over i)).gap)

variable {v : FinPlace F}

theorem inflateRule : InflateRule where
  trace {W} _ _ _ R h x := by
    let A := R.comp (ContinuousMonoidHom.inl W SU2)
    have he : R = A.sp 0 := by
      rw [Param.sp_zero]
      ext ⟨w, u⟩
      exact h w u
    have he' : R.weilPart = A := (congrArg Param.weilPart he).trans (Param.weilPart_sp_zero _)
    rw [he']
    rfl

attribute [local instance] inflateRule

lemma WeilTrace.roots_eq (h : WeilTrace ι X P v) (hP : (P.locFin v).Unramified) :
    P.gFrobRoots v = (X.gFrobRoots v).map ι := by
  refine eq_of_pos_power (P.zero_notMem_roots _) (by simp [FRep.gFrobRoots]) ?_
  intro n hn
  obtain ⟨g, he, hg⟩ := LocalWeil.exists_lift_na (AbsGal.gFrob v.Comp ^ n) (-n) (by simp)
  rw [← LocalWeil.deg_eq] at hg
  rw [unram_right hP g n hg, h g (by omega), he, Multiset.powerSum_map,
    FRep.gFrobRoots, FRep.powerSum_roots, FinPlace.gFrob, ← map_pow]
  rfl

lemma satake_of_weilTrace [LocSM1 K] (h : ∀ᶠ v in cofinite, WeilTrace ι X P v) :
    Satake ι X P := by
  filter_upwards [h, LocSM1.unram P] with v hv hv' using hv.roots_eq hv'

lemma weilTrace_artin [LocCompatible K]
    (h : ∀ g, P.char g = ι (X.char (ZF.gal K e g))) :
    WeilTrace ι X P v := by
  obtain ⟨t, ht⟩ := LocCompatible.gal_fin (K := K) e v v.loc rfl
  have he (x y) : (P.locFin v).char (x, y) = ι ((X.loc v).char (LocalWeil.toGalois _ x)) := by
    rw [Param.locFin, Param.char_comp, h, ht, FRep.char_conj]
    rfl
  intro g _
  rw [InflateRule.trace _ (by intros;rw [he, he]), he]

/-- Transport a cofinite statement downstairs, for all places above. -/
lemma eventually_fibers {α β : Type*} {p : α → Prop}
    (h : ∀ᶠ x in cofinite, p x) (f : α → β) :
    ∀ᶠ y in cofinite, ∀ x, f x = y → p x := by
  filter_upwards [((eventually_cofinite.mp h).image f).compl_mem_cofinite] with y hy
  exact fun x hx => by_contra fun hn => hy ⟨x, hn, hx⟩

lemma eventually_away : ∀ᶠ v : FinPlace F in cofinite, v.p.val ≠ p := by
  rw [eventually_cofinite]
  exact (FinPlace.finite_over F ⟨p, Fact.out⟩).subset
    (fun _ hv => Subtype.ext (not_ne_iff.mp hv))

end OAI.NumberTheory.Langlands.GaloisReciprocity
