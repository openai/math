module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorAxis
public import OAI.NumberTheory.Transcendence.Geo.Spread.Models
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Limit.Local

/-!
# Staircase

Fill in all the models and cartesian squares / points needed for
applying the detector criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory AlgebraicGeometry LogSch LogFam Opposite Vertex Geo Cell Module

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  space Map.space spaceScalar

open Spread Filter

/-- Smooth projective. -/
abbrev SP : MorphismProperty Scheme.{0} := (@Smooth : MorphismProperty _) ⊓ @IsProjective

structure Staircase {n : ℕ} (B : Box n) (X : SchFT ℚ)
    (x : X.X.pt (B.R (full n))) (p : Nat.Primes) where
  m : ℕ
  W : SchFT (AwayFactorial m)
  good : SP W.π
  wx : Link (awayToRat m) X W
  y : B.OPoints p W.X
  sees : (y.pt (full n)).map (B.O p (full n)).subtype = wx.hom.pt x
  η : AwayFactorial m →+* ℤ_[p]
  Z : SchFT ℤ_[p]
  wz : Link η Z W
  G : SchFT ℚ_[p]
  zg : Link (algebraMap ℤ_[p] ℚ_[p]) G Z
  xg : Link (algebraMap ℚ ℚ_[p]) G X
  square : xg.hom ≫ wx.hom = zg.hom ≫ wz.hom

namespace Staircase

variable {n : ℕ}

lemma flatAway (m : ℕ) : (awayToRat m).Flat := by
  let := (awayToRat m).toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := AwayFactorial m) (A := ℚ)
    (Subsingleton.elim ..)
  have : IsFractionRing (AwayFactorial m) ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (m.factorial : ℤ)) _ _
  exact IsLocalization.flat _ (nonZeroDivisors (AwayFactorial m))

open CategoryTheory.Limits

lemma away_fp (m : ℕ) (W : SchFT (AwayFactorial m)) [Smooth W.π] :
    LocallyOfFinitePresentation (Limits.terminal.from W.X) := by
  let u := Sp.map (algebraMap ℤ (AwayFactorial m))
  have : IsOpenImmersion u := IsOpenImmersion.of_isLocalization (m.factorial : ℤ)
  have : IsIso (Limits.terminal.from (Sp ℤ)) :=
    (terminalIsoIsTerminal specZIsTerminal).isIso_inv
  rw [← terminal.comp_from W.π, ← terminal.comp_from u]
  infer_instance

lemma xg_exists {m : ℕ} {p : Nat.Primes}
    {X : SchFT ℚ} {W : SchFT (AwayFactorial m)} {Z : SchFT ℤ_[p]} {G : SchFT ℚ_[p]}
    {η : AwayFactorial m →+* ℤ_[p]}
    (wx : Link (awayToRat m) X W) (wz : Link η Z W)
    (zg : Link (algebraMap ℤ_[p] ℚ_[p]) G Z) :
    ∃ xg : Link (algebraMap ℚ ℚ_[p]) G X, xg.hom ≫ wx.hom = zg.hom ≫ wz.hom := by
  let u := Sp.map (algebraMap ℚ ℚ_[p])
  have h := zg.pb.paste_horiz wz.pb
  rw [QLZ.sp_ext (Sp.map (algebraMap ℤ_[p] ℚ_[p]) ≫ Sp.map η) (u ≫ Sp.map (awayToRat m))] at h
  let v := wx.pb.lift _ _ (h.w.trans (Category.assoc ..).symm)
  have e : v ≫ wx.hom = _ := wx.pb.lift_fst ..
  rw [← e] at h
  exact ⟨⟨v,h.of_right (wx.pb.lift_snd ..) wx.pb⟩, e⟩

theorem eventually [BasicFacts.{0}] (B : Box n) (X : SchFT ℚ)
    (x : X.X.pt (B.R (full n))) (hx : B.Faces x) (good : SP X.π) :
    ∀ᶠ p in cofinite, Nonempty (Staircase B X x p) := by
  let : Spreads SP := ⟨fun hf hlfp hp =>
    (hf.spread (@Smooth : MorphismProperty Scheme.{0}) hlfp hp.1).and
      (hf.spread (@IsProjective : MorphismProperty Scheme.{0}) hlfp hp.2)⟩
  obtain ⟨m,W,hW,⟨e⟩⟩ := (sft_descends_rat X SP good).exists
  let wx : Link (awayToRat m) X W :=
    ((SFT.Cart.ofIso e).comp (W.cart _)).cast (Category.id_comp _)
  have : Smooth W.π := hW.1
  have := away_fp m W
  filter_upwards [eventually_awayToPadicInt m, B.spread W _ (hx.pt wx.hom)] with p ⟨η⟩ ⟨y,hy⟩
  let Z := W.baseChange (Sp.map η)
  obtain ⟨xg,h⟩ := xg_exists wx (W.cart (Sp.map η)) (Z.cart _)
  exact ⟨⟨m,W,hW,wx,y,hy,η,Z,W.cart _,_,Z.cart _,xg,h⟩⟩

variable {B : Box n} {X : SchFT ℚ} {x : X.X.pt (B.R (full n))} {p : Nat.Primes}
    (r : Staircase B X x p)

local instance : SP.IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth) (Q := @IsProjective)

lemma goodZ : SP r.Z.π := MorphismProperty.of_isPullback r.wz.pb r.good

lemma goodG : SP r.G.π := MorphismProperty.of_isPullback r.zg.pb r.goodZ

lemma square_sheet (i : ℤ) (a) :
    r.xg.sheet i (r.wx.sheet i a) = r.zg.sheet i (r.wz.sheet i a) := by
  let k : Link ((algebraMap ℤ_[p] ℚ_[p]).comp r.η) r.G r.W :=
    (r.zg.comp r.wz).cast (Sp.map_comp _ _).symm
  exact (r.wx.sheet_comp r.xg k r.square i a).trans (r.wz.sheet_comp r.zg k rfl i a).symm

lemma span_pairs {I : Type} (d : Basis I ℚ ((Cell.single X).HD ((n:ℤ)+1))) :
    B.pairs X x d = Submodule.span ℂ
      (Set.range (fun a => B.pair X x d (r.wx.sheet _ a))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    simp only [SetLike.mem_coe]
    induction b using (r.wx.sheet_bc (flatAway _) _).induction with
    | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul c a =>
      rw [map_smul, ← IsScalarTower.algebraMap_smul ℂ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact B.pair_mem X x d _

def readingForm (a : Sheet r.W ((n:ℤ)+1)) :
    (ad (B.O p (full n))).Forms :=
  ((globalEval r.W (r.y.pt (full n))).f _ a.val).val

lemma readingForm_read (a : Sheet r.W ((n:ℤ)+1)) (j) :
    B.inclReading p (r.readingForm a) j = B.reading X x (r.wx.sheet _ a).val j := by
  rw [Box.reading_apply]
  exact congrArg (fun z => B.Rread j z.val)
    (globalEval_natural (X := r.W) (Y := X) r.wx.vertex
      (r.y.pt (full n)) x _ r.sees.symm _ a.val).symm

/-! ### The reductions -/

variable (s : ℕ)

def mod : ℤ_[p] →+* ZMod (p.val^s) := PadicInt.toZModPow s

def level : SchFT (ZMod (p.val^s)) := r.Z.baseChange (Sp.map (mod s))

def zl : Link (mod s) (r.level s) r.Z := r.Z.cart _

lemma good_level : SP (r.level s).π :=
  MorphismProperty.of_isPullback (r.zl s).pb r.goodZ

def wl : Link ((mod s).comp r.η) (r.level s) r.W :=
  ((r.zl s).comp r.wz).cast (Sp.map_comp _ _).symm

lemma finite_put (i : ℤ) (a : Sheet r.W i) :
    (r.zl s).edge i (put r.Z i (r.wz.sheet i a)) =
      (insertSeed (r.level s)).H i ((r.wl s).vertex.sec.H i ((gforms r.W).cl a.val)) := by
  rw [Link.edge_put, r.wz.sheet_comp _ (r.wl s) rfl, put_eq]
  exact congrArg _ (((r.wl s).form.H_cl a.property).symm)

def q : B.QPoints p s (r.level s).X :=
  (r.y.reduce (r.wl s) (RingHom.id _)).choose

lemma q_full :
    (r.wl s).vertex.hom.hom.pt ((r.q s).pt (full n)) =
      (r.y.pt (full n)).map (B.red p s) :=
  (r.y.reduce (r.wl s) (RingHom.id _)).choose_spec _

end Staircase

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
