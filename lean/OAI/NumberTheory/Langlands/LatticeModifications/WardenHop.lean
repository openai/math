module

public import OAI.NumberTheory.Langlands.LatticeModifications.Incandescent
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Ambi
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam
import OAI.NumberTheory.Langlands.LatticeModifications.Remark
import OAI.NumberTheory.Langlands.SenDensity
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Reading the flipped scene
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Campaign Wall

open FieldSetup.Scope.Quake AG Filter

namespace Campaign.Sticker

open AlgebraicGeometry.Langlands

open Roam Scene
variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] {P : Plaques J D}
    {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

def Shown (h : Sticker P C.Strings) :=
  ∀ (A : House F.K) (x : C.Tune (F.perf A)), Clear A fun a z =>
    h a (x.map (F.eval z)).toFramed.strings

variable {h : Sticker P C.Strings}

lemma Shown.legible (k : h.Shown) (a) : C.Legible (h a) := by
  intro A _ _ _ _ _ _ x
  exact (k ⟨AffinoidAlg.of F.K A⟩ x.tune).2 a

lemma Shown.patterned [Sampling.RippleAPI.{0}] (k : h.Shown) {r}
    (p : h.Plateau C.ball r) : h.Patterned C.ball := by
  intro a x c hc ε hp
  -- slightly larger VG ball (cf Kindle)
  obtain ⟨d,hd,le,vg⟩ : ∃ d > 0, d ≤ c ∧ Sampling.VG F.K d := by
    let := denselyNormedFieldOfIsAlgClosed F.K
    obtain ⟨y,lt,hi⟩ := NormedField.exists_lt_norm_lt F.K (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    have pos := (Real.exp_pos _).trans lt
    exact ⟨_, neg_pos.mpr (Real.log_neg pos hi),
      neg_le.mpr ((Real.lt_log_iff_exp_lt pos).mpr lt).le, y,
      by rw [neg_neg,Real.exp_log pos]⟩
  obtain ⟨I,_,v,_,_,_,_,dense,_⟩ := Sampling.RippleAPI.ballot.{0}
    (k.legible a) x hd vg
  have lc : IsLocallyConstant (fun b z => h b (v.strings z)) :=
    (k ⟨AffinoidAlg.of F.K (TateAlg I F.K)⟩ v.tune).1
  filter_upwards [lc.eventually_eq a] with b hb y hy
  obtain ⟨z,-,hz⟩ := dense y (C.antitone_ball _ le hy) r
  rw [p b _ _ hz,p a _ _ hz,show h b _ = _ from congrFun hb z,
    sub_self,abs_zero]
  exact hp.le

end Campaign.Sticker

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
  {D : Diadem g} {k : Crown D} {z : g.Tags}
  (leg : ∀ i, (g.quake z i).Legal) (u : B → Bool)

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

namespace Rise

def hop (x : (g.scene u z).Strings) (leg : ∀ i, (g.quake z i).Legal) :
    (g.scene g.base z).Strings :=
  strings _ (strings_surjective leg u x).choose

lemma hop_eq (x : g.Sites z) :
    hop u (strings u x) leg = strings g.base x := by
  let y := (strings_surjective leg u (strings u x)).choose
  funext i
  have eq : y i = {x i with label := (y i).label} :=
    (Open.complete (leg i).orders (u i)).injective
      (Site.ext (congrFun (strings_surjective leg u _).choose_spec i) rfl)
  change (y i).string false = _
  rw [eq]

lemma hop_smul (x : (g.scene u z).Strings) (j : (l.roster B).JAll) :
    hop u (j • x) leg = j • hop u x leg := by
  obtain ⟨x,rfl⟩ := strings_surjective leg u x
  rw [hop_eq]
  exact hop_eq leg u (fun i => (x i).remark (j i))

lemma hop_ball (d) :
    ∀ᶠ r in atTop, ∀ x, ∀ y ∈ (g.scene u z).ball x r,
      hop u y leg ∈ (g.scene g.base z).ball (hop u x leg) d := by
  choose c h using fun i => Open.toll (leg i).orders
  filter_upwards [eventually_all.mpr fun i => eventually_ge_atTop (d + c i)] with r hr x y hy
  obtain ⟨x,rfl⟩ := strings_surjective leg u x
  obtain ⟨y,rfl⟩ := strings_surjective leg u y
  rw [hop_eq,hop_eq]
  intro i
  exact ((h i).synch_same (x i) (y i) (u i) false
    ((hy i).link.mono (fun _ => hr i))).box

end Rise

namespace Crown

variable (k : Crown D) (X : D.Rig)

def flip (d : VDivR X.farm.param) (leg : ∀ i, (g.quake z i).Legal) :
    Sticker (l.setting B).plaques (g.scene u z).Strings :=
  fun b x => (k.lamp X z).post d b (Rise.hop u x leg)

def Flips (leg : ∀ i, (g.quake z i).Legal) : Prop := ∀ d, Sticker.Shown (k.flip u X d leg)

lemma Flips.regular [Sampling.RippleAPI.{0}] (h : k.Flips u X leg) (proper : (k.lamp X z).Proper) (d) :
    ∀ᶠ r in atTop, Sticker.Regular (k.flip u X d leg) (g.scene _ _).ball r := by
  obtain ⟨b,hh⟩ := proper.regular d
  filter_upwards [Rise.hop_ball leg u b] with r hr
  have p : ∀ r' ≥ r, Sticker.Plateau (k.flip u X d leg) (g.scene _ _).ball r' :=
    fun _ ge a x y hy => hh.plateau _ le_rfl _ _ _ (hr x y ((g.scene _ _).antitone_ball _ ge hy))
  refine ⟨?_,?_,fun _ => hh.printed _, p, (h d).patterned (p _ le_rfl)⟩
  · obtain ⟨C,hC⟩ := hh.bounded
    exact ⟨C,fun _ _ => hC ..⟩
  · intro a j x
    rw [flip,flip,hh.natural,Rise.hop_smul]

end Crown
open Scene

theorem Census.Shines.ambi {c : Census} [VoltageAPI] [Sampling.RippleAPI.{0}]
    (h : c.Shines) (j : c.Sparking)
    (flips : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
      {D : Diadem g} {k : Crown D} {z}, c.accept k → D.Fits z →
      ∀ u X leg, k.Flips u X (z := z) leg) : c.Ambi := by
  constructor
  intro F _ _ S p l B _ _ g D k y Z hk X hx G v s x P a fit legal u d
  have leg : ∀ i, (g.quake (G.tags v) i).Legal := by
    intro i
    rw [G.quake]
    exact legal i
  let w := g.split (G.fresco s x P a)
  let b := (l.setting B).plaques.diagram Classical.ofNonempty
  let e := (k.dye X hx).right (g.sideWeight u w)
  have eq d b z : k.flip u X d leg b (Rise.strings _ z) =
      (k.lamp X (G.tags v)).post d b (Rise.strings _ z) := by
    rw [Crown.flip,Rise.hop_eq]
  have hv b z := (eq e b z).trans (j.sparks hk fit leg X hx z b _)
  have fp := flips hk fit u X leg
  have reg := Crown.Flips.regular (h := fp) (proper := h.proper hk fit X)
  obtain ⟨r,rd,re⟩ := ((reg d).and (reg e)).exists
  refine ⟨⟨1,g.vote u w,k.flip u X e leg b⟩,k.flip u X d leg,r,
    G.matchedAt v s x P a u legal _ (hv b), ?_, rd, Lens.trap ?_, fun z b => eq d b z⟩
  · obtain ⟨C,hC⟩ := re.bounded
    exact ⟨zero_le_one,⟨C,hC b⟩,re.plateau _ le_rfl b⟩
  intro a x s hs vg
  have e0 : (fun y => k.flip u X d leg a y - k.flip u X e leg b y)
      = k.flip u X (d-e) leg a := by
    funext y
    obtain ⟨z,rfl⟩ := Rise.strings_surjective leg u y
    rw [hv b, ← hv a,eq,eq,eq]
    exact (map_sub (X.M.read X.r D.stamp.t _ a) d e).symm
  change Booklet _ _ (fun y => _ - k.flip u X e leg b y)
  rw [e0]
  exact Sampling.RippleAPI.ballot.{0} ((fp _).legible _) x hs vg

end OAI.NumberTheory.Langlands.LatticeModifications
