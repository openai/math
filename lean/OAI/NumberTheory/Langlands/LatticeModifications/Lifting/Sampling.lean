module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Route
import OAI.NumberTheory.Langlands.Law.Step
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Station from observations sample by sample

Compose with a left tensor for scaling, then take a step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open Filter Topology Law

variable {I N : Type} {A C W H : Ac.{0}} [Tensor A] [Abel A] [Measured A] [Abel H]

namespace Panel
variable {F : I → AF C H} {p : Panel F}

local notation "P" => p.exact

/-- Conditions on per-sample observations. Effacement separate, as on a palette
one needs only check that on generators. -/
structure Samples (l : I → Length H ℝ) (U : UFrame I)
    (V : I → AF p.exact.cat A) (r : I → ℝ) (μ : C → ℝ) : Prop where
  nonneg i : 0 ≤ r i
  mass X : Tendsto (fun i => r i * len A (V i X)) U.f (𝓝 (μ ((P).incl X)))
  inv {X Y} (e : IsoA X Y) : μ X = μ Y
  mono {X Y} (f : Mor X Y) :
    p.Mono ((P).incl.map f) → ∀ i, ((V i).map f).Monic
  epi {X Y} (f : Mor X Y) :
    p.TracksPush ((P).incl.map f) → ∀ i, ((V i).map f).Epic
  bound {X Y} (f : Mor X Y) (h : ((P).incl.map f).IsIso) :
    ∃ e : I → ℝ, Tendsto e U.f (𝓝 0) ∧
      ∀ᶠ i in U.f,
        r i * (len A (V i Y) - (len A).rk ((V i).map f))
          ≤ p.gap l ((P).incl X) ((P).incl Y) i + e i

variable (S : ActionA C A) (b : N → A)
local notation "box" X:max n:max => p.exact.of (S (p.exact.incl X) (b n))

/-- Recognition for sample observations; `coeff` can use pre-tests filling up
to negligible corank. -/
structure Sight (U : UFrame I) (V : I → AF p.exact.cat A) (r : I → ℝ) where
  v : ∀ i X n, IsoA (V i (box X n)) (V i X ⊗ₒ b n)
  slot : ∀ {X Y} (f : Mor X Y) n, ∃ k : Mor (box X n) (box Y n),
    (P).incl.map k = S.map ((P).incl.map f) (aid (b n)) ∧
    ∀ i, (V i).map k ≫ₐ (v i Y n).hom =
      (v i X n).hom ≫ₐ ((V i).map f ⊗ₐ aid _)
  coeff : ∀ X {n m} (g : Mor (b n) (b m)),
    ∃ (Z : (P).cat) (f : Mor Z (box X n)) (k : Mor Z (box X m))
      (G : I → A) (q : ∀ i, Mor (G i) (V i Z)),
      (P).incl.map f ≫ₐ S.map (aid _) g = (P).incl.map k ∧
      Tendsto (fun i => r i * (len A (V i (box X n)) -
        (len A).rk (q i ≫ₐ (V i).map f))) U.f (𝓝 0) ∧
      ∀ i, q i ≫ₐ (V i).map k ≫ₐ (v i X m).hom =
        q i ≫ₐ (V i).map f ≫ₐ (v i X n).hom ≫ₐ (aid _ ⊗ₐ g)

end Panel

namespace Palette
variable {F : I → AF W H}

/-- Vanishing subterm inclusions by generator. -/
def Vanish (p : Palette F) (U : UFrame I) (V : I → AF p.panel.exact.cat A) (r : I → ℝ) :
    Prop :=
  ∀ {X} (u : Cut F X) (h : p.basic u), ∃ (u' : Cut F X) (hu' : p.Term u') (he : u' ≤ u),
    Tendsto (fun i => r i * (len A).rk ((V i).map (narrow hu' (Term.gen h) he))) U.f (𝓝 0)

end Palette

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Panel.Samples

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology Law

variable {I N : Type} {A C W H : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    [Abel H] [TensorMeasured A] [AllLengths A] [Serre.Available.{0}]
variable {F : I → AF C H} {p : Panel F} {l : I → Length H ℝ} {U : UFrame I}
    {V : I → AF p.exact.cat A} {r : I → ℝ} {μ : C → ℝ} (h : Samples l U V r μ)

local notation "P" => p.exact
local notation "D" => Step U A
local notation "R" => U.ranked (fun _ => A)
local notation "j" => U.rankedDiagT A

def weight (i : I) : A :=
  (AllLengths.exists_len (C := A) _ (h.nonneg i)).choose

abbrev shift (i : I) := tLeft (h.weight i)

omit [Serre.Available] in
theorem scales i : (h.shift i).Scales (r i) := by
  rw [← (AllLengths.exists_len (C := A) _ (h.nonneg i)).choose_spec]
  exact tLeft_scales _

omit [Serre.Available] in
theorem length (X) :
    Tendsto (fun i => len A (h.shift i (V i X))) U.f (𝓝 (μ ((P).incl X))) :=
  (h.mass X).congr' (.of_forall fun i => ((h.scales i).len_mul _).symm)

def read : AF p.exact.cat (D) :=
  (R).into (fun i => (V i).seq (h.shift i)) (fun X => ok_of_tendsto _ (h.length X))

theorem read_map {X Y} (f : Mor X Y) :
    h.read.map f = (R).map (h.read X) (h.read Y)
      (fun i => (h.shift i).map ((V i).map f)) := rfl

theorem read_len X : len (D) (h.read X) = μ ((P).incl X) :=
  tendsto_nhds_unique (U.ranked_transfers _ (h.read X)) (h.length X)

theorem read_rk {X Y} (f : Mor X Y) :
    Tendsto (fun i => r i * (len A).rk ((V i).map f)) U.f
      (𝓝 ((len (D)).rk (h.read.map f))) := by
  rw [read_map]
  apply ((U.ranked_transfers _).rk _ _ _).congr'
  exact .of_forall fun i => (h.scales i).rk_mul _


theorem read_mono {X Y} (f : Mor X Y)
    (hf : p.Mono ((P).incl.map f)) :
    (h.read.map f).Monic := by
  rw [read_map]
  exact (R).map_monic _ _ (.of_forall fun i =>
    (h.scales i).exact.map_monic (h.mono _ hf i))

theorem read_epi {X Y} (f : Mor X Y)
    (hf : p.TracksPush ((P).incl.map f)) :
    (h.read.map f).Epic := by
  rw [read_map]
  exact (R).map_epic _ _ (.of_forall fun i =>
    (h.scales i).exact.map_epic (h.epi _ hf i))

theorem station (eff : ∀ Y, ∃ (X : p.exact.cat) (f : Mor X Y),
    ((P).incl.map f).IsIso ∧ h.read.map f = 0) :
    Station l U h.read where
  mass e := by rw [h.read_len, h.read_len, h.inv e]
  mono := h.read_mono
  epi := h.read_epi
  efface := eff
  bound f d hf hd := by
    rw [h.read_len]
    obtain ⟨e,he,t⟩ := h.bound f hf
    rw [← add_zero d]
    apply le_of_tendsto_of_tendsto ((h.mass _).sub (h.read_rk f)) (hd.add he)
    simp only [mul_sub] at t
    exact t

variable {S : ActionA C A} {b : N → A} (v : Sight S b U V r)
local notation "box" X:max n:max => p.exact.of (S (p.exact.incl X) (b n))

def aim (i) X n :
    IsoA (h.shift i (V i (box X n))) (h.shift i (V i X) ⊗ₒ b n) :=
  ((h.shift i).iso (v.v i X n)).trans (tAssoc ..).symm

def move X n :
    IsoA (h.read (box X n)) (h.read X ⊗ₒ (j) (b n)) :=
  (R).iso _ _ fun i => h.aim v i X n

theorem move_hom X n :
    (h.move v X n).hom = (R).map _ _ (fun i => (h.aim v i X n).hom) := rfl

omit [TensorMeasured A] [Serre.Available] in
theorem aim_rec (i) {X Y n m} {Z : A}
    (u : Mor Z (V i (box X n))) (w : Mor Z (V i (box Y m)))
    (f : Mor (V i X) (V i Y)) (g : Mor (b n) (b m))
    (e : w ≫ₐ (v.v i Y m).hom = u ≫ₐ (v.v i X n).hom ≫ₐ (f ⊗ₐ g)) :
    (h.shift i).map w ≫ₐ (h.aim v i Y m).hom =
      (h.shift i).map u ≫ₐ (h.aim v i X n).hom ≫ₐ ((h.shift i).map f ⊗ₐ g) := by
  apply (tAssoc (h.weight i) (V i Y) (b m)).hom_isIso.cancel_right.mp

  have t : ((h.shift i).map f ⊗ₐ g) ≫ₐ (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ (h.shift i).map (f ⊗ₐ g) := tAssoc_nat (aid _) f g
  simp only [aim, IsoA.trans_hom, IsoA.symm_hom, AF.iso_hom, Mor.seq_assoc, t, IsoA.inv_hom,
    IsoA.inv_hom_seq, Mor.seq_aid, ← AF.map_seq, e]

omit [Tensor A] [TensorMeasured A] [AllLengths A] in
/-- Pass a test restriction, shrinking the test to an image to control length. -/
theorem test (X Y Z : D)
    (f : ∀ i, Mor (Z.rep i) (X.rep i))
    (g k : ∀ i, Mor (Z.rep i) (Y.rep i))
    {G : I → A} (q : ∀ i, Mor (G i) (Z.rep i))
    (e : ∀ i, q i ≫ₐ g i = q i ≫ₐ k i)
    (t : Tendsto (fun i => len A (X.rep i) - (len A).rk (q i ≫ₐ f i)) U.f (𝓝 0)) :
    ∃ (W : D) (a : Mor W Z), (a ≫ₐ (R).map Z X f).Epic ∧
      a ≫ₐ (R).map Z Y g = a ≫ₐ (R).map Z Y k := by
  let W : D := ⟨fun i => (q i).range.obj, by
    obtain ⟨c,hc⟩ := Z.2
    exact ⟨c,hc.mono fun i hi => ((len A).rk_le_tgt (q i)).trans hi⟩⟩
  let q' (i) : Mor (W.rep i) (Z.rep i) := (q i).range.incl
  refine ⟨W,(R).map W Z q', ?_, ?_⟩
  · rw [← ULPlan.map_seq]
    apply (len_faithful _).epic_of_rk
    symm
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique ((U.ranked_transfers _ X).sub ((U.ranked_transfers _).rk _ _ _))
    apply t.congr'
    refine .of_forall fun i => ?_
    dsimp [q']
    rw [← (len A).rk_epic_seq (q i).factor_epic (_ ≫ₐ f i)]
    rw [← Mor.seq_assoc, Mor.factor_incl]
  · rw [← ULPlan.map_seq, ← ULPlan.map_seq]
    apply congrArg ((R).map W Y)
    funext i
    apply (q i).factor_epic.cancel.mp
    dsimp [q']
    rw [← Mor.seq_assoc, ← Mor.seq_assoc, Mor.factor_incl, e]

theorem slot {X Y} (f : Mor X Y) n :
    ∃ k : Mor (box X n) (box Y n),
      (P).incl.map k = S.map ((P).incl.map f) (aid (b n)) ∧
      h.read.map k ≫ₐ (h.move v Y n).hom =
        (h.move v X n).hom ≫ₐ (h.read.map f ⊗ₐ aid _) := by
  obtain ⟨k,e,t⟩ := v.slot f n
  refine ⟨k,e,?_⟩
  erw [move_hom,move_hom,read_map,read_map,← (R).map_aid, ← ULPlan.map_tensor,
    ← ULPlan.map_seq, ← ULPlan.map_seq]
  apply congrArg ((R).map _ _)
  funext i
  have u := h.aim_rec v i (X := X) (Y := Y) (n := n) (m := n)
    (aid _) ((V i).map k) ((V i).map f) (aid _) ((t i).trans (Mor.aid_seq _).symm)
  rw [AF.map_aid,Mor.aid_seq] at u
  exact u

set_option backward.isDefEq.respectTransparency.types false in
theorem coeff X {n m} (g : Mor (b n) (b m)) :
    ∃ (Z : (P).cat) (f : Mor Z (box X n)) (k : Mor Z (box X m))
      (G : D) (q : Mor G (h.read Z)),
      (P).incl.map f ≫ₐ S.map (aid _) g = (P).incl.map k ∧
      (q ≫ₐ h.read.map f).Epic ∧
      q ≫ₐ h.read.map k ≫ₐ (h.move v X m).hom =
        q ≫ₐ h.read.map f ≫ₐ (h.move v X n).hom ≫ₐ (aid _ ⊗ₐ (j).map g) := by
  obtain ⟨Z,f,k,G,q,e,t,s⟩ := v.coeff X g
  refine ⟨Z,f,k,?_⟩
  simp only [e,true_and]
  have jg : (j).map g = (R).map _ _ (fun _ => g) := rfl
  rw [move_hom,move_hom,read_map,read_map,jg,← (R).map_aid, ← ULPlan.map_tensor,
    ← ULPlan.map_seq, ← ULPlan.map_seq, ← ULPlan.map_seq]
  apply test _ _ _ _ _ _ (fun i => (h.shift i).map (q i))
  · intro i
    have u := h.aim_rec v i (X := X) (Y := X) (n := n) (m := m)
      (q i ≫ₐ (V i).map f) (q i ≫ₐ (V i).map k) (aid _) g (by simp only [Mor.seq_assoc,s])
    simp only [AF.map_seq, AF.map_aid, Mor.seq_assoc] at u
    exact u
  · apply t.congr'
    refine .of_forall fun i => ?_
    change _ = len A (h.shift i (V i (box X n))) -
      (len A).rk ((h.shift i).map (q i) ≫ₐ (h.shift i).map ((V i).map f))
    rw [← AF.map_seq, (h.scales i).rk_mul, (h.scales i).len_mul]
    exact mul_sub ..

open Double

include v in
theorem finish [Calc] [EnvelopeAPI] [AmplificationAPI]
    (t : Station l U h.read) (hp : p.Closed) (s : p.Scale l U S)
    (hb : Batteries b)
    (hm : ∀ n m, ∃ u, Nonempty (IsoA (b n ⊗ₒ b m) (b u)))
    (join : JoinPrinciple A) :
    ∃ L, Compatible s.coarse.action L ∧
      ∀ X, L.mass ((p.coarse l U).of X) = μ X := by
  have hc : Compatible s.fine.action (observe (t.obs hp) (j)) :=
    ⟨step_realizable _, t.recognize hp s hb hm
      (fun a => ((U.rankedDiag_scales _).len_mul a).trans (one_mul _))
      (fun X n => (h.move v X n).symm) (h.slot v) (h.coeff v)⟩
  obtain ⟨L,hL,w⟩ := t.finish hp join (j) s hc
  exact ⟨L,hL,fun X => (w ((P).of X)).trans (h.read_len _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Panel.Samples

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Palette
open scoped Ac
open Law Double

public theorem finishSamples {I N : Type} {A C H : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    [Abel H] [TensorMeasured A] [AllLengths A] [Serre.Available.{0}]
    [Calc] [EnvelopeAPI] [AmplificationAPI]
    {F : I → AF C H} {p : Palette F} {l : I → Length H ℝ} {U : UFrame I}
    {V : I → AF p.panel.exact.cat A} {r : I → ℝ} {μ : p.cat → ℝ}
    {S : ActionA p.cat A} {b : N → A}
    (h : Panel.Samples l U V r μ) (v : Panel.Sight S b U V r) (e : p.Vanish U V r)
    (s : p.panel.Scale l U S)
    (hb : Batteries b)
    (hm : ∀ n m, ∃ u, Nonempty (IsoA (b n ⊗ₒ b m) (b u)))
    (join : JoinPrinciple A) :
    ∃ L, Compatible s.coarse.action L ∧
      ∀ X, L.mass ((p.panel.coarse l U).of X) = μ X := by
  refine h.finish v (h.station (efface _ ?_)) p.closed s hb hm join
  intro _ _ hu
  refine effaced _ h.read_mono h.read_epi ?_ hu
  intro _ u hu
  obtain ⟨u',hu',he,t⟩ := e u hu
  exact ⟨u',hu',he,(len_faithful _).rk_eq_zero.mp (tendsto_nhds_unique (h.read_rk _) t)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Palette
