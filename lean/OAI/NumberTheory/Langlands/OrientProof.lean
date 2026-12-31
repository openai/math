module

public import OAI.NumberTheory.Langlands.LatticeModifications.EditLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.AG.Acyclic
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetInvariant
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.AG.Op.Rescale

/-!
# Constructing normalized jet orientations

Each step of the iso bundle tower admits a strong orientation. These
can be rescaled inductively for compatibility with the Teichmuller
digit charts. Indeed at the single pair of standard lattices this uses
that the operations are one-dimensional, and then acyclicity gives
the compatibility universally (invariance by jet translation).
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]

/-- The digit chart over the pair of standard lattices. -/
@[expose] public def ChartIso : Prop :=
  ∀ l : ℕ, IsPullback (teich.bead p k n E l) (toPt _) (ends ..)
    (prod.lift (latSpace.stdHom ..) (latSpace.stdHom ..))

variable {p k n E} {T : Space k} {i o : T ⟶ latSpace p k n E} {l : ℕ}
  (P : isoBundle.Pen l i o)

omit [Finite E] in
lemma std2 (h : ChartIso p k n E) (l : ℕ) (T : Space k) :
    IsPullback (prod.snd ≫ teich.bead p k n E l) prod.fst (ends ..)
      (prod.lift (toPt T ≫ latSpace.stdHom ..) (toPt _ ≫ latSpace.stdHom ..)) :=
  (prod.isPullback ..).flip.paste_horiz (h l)

lemma std4 (h : ChartIso p k n E) :
    IsPullback (P.chart ≫ isoBundle.jet ..) prod.fst (ends ..) (prod.lift i o) := by
  have s := pull_right (pull_left (std2 h l T) P.a P.a_tgt) P.b P.b_src
  simp only [P.a_src, P.b_tgt] at s
  exact s

lemma chartSquare (h : ChartIso p k n E) :
    IsPullback P.chart prod.fst (isoBundle.base ..) (𝟙 _) :=
  .of_right (std4 P h) P.chart_base (isoBundle.isPullback ..)

public lemma digitIso (h : ChartIso p k n E) : JetDigitIso p k n E where
  isIso P := (chartSquare P h).isIso_fst_of_isIso

variable [ChowBM k] [Biv (Space k)] [Orientation k]


public lemma _root_.OAI.NumberTheory.Langlands.AG.Op.transport_post
    {C : Type 1} [Category.{1} C] [BM C] [Biv C] [Limits.HasPullbacks C]
    {X Y T Z W : C} {f : Y ⟶ X} {u : T ⟶ X}
    {v : Z ⟶ Y} {p : Z ⟶ T} {v' : W ⟶ Y} {p' : W ⟶ T}
    (α : Op f) (s : IsPullback v p f u) (s' : IsPullback v' p' f u)
    (hp : BRep p) {b : W ⟶ Z} (hb : BProper b) (ev : b ≫ v = v') (ep : b ≫ p = p') :
    (α.base s').post b ep = α.base s := by
  subst v' p'
  apply Op.ext
  intro _ _ _ _ a _ r x
  obtain ⟨_,c,q,t⟩ := obtain_pb b a
  let h := t.paste_vert r
  rw [Op.post_act _ hb hp r t rfl h, Op.base_act,Op.base_act]
  exact (α.act_transport _ _ (b := q) (by rw [← Category.assoc,← t.w,Category.assoc]) rfl x).symm


variable (p k n E) in
public structure Inputs : Prop where
  one : ∃ α : Op (ends p k n E 1), α.Strong (-gaugeDim n E : ℤ)
  step {l : ℕ} (hl : 0 < l) :
    ∃ β : Op (lower le_self_add : isoJet p k n E (l+1) ⟶ isoJet p k n E l),
      β.Homotopy (-gaugeDim n E : ℤ)

  chart : ChartIso p k n E
  ac {l : ℕ} (hl : 0 < l) : BAcyclic (src p k n E l)
  span {l : ℕ} (α : Op (toPt (teich p k n E l))) : ∃ q : ℚ, α = q • teich.orient ..
  zero (h : BEquiv (toPt (teich p k n E 0))) : teich.orient .. = h.op

variable (H : Inputs p k n E)

variable (p k n E) in
structure Stage (l : ℕ) where
  α : Op (ends p k n E l)
  strong : α.Strong (-jetDim n E l : ℤ)
  matchChart : ∀ {T : Space k} {i o : T ⟶ latSpace p k n E}
    (P : isoBundle.Pen l i o),
    ((teich.orient ..).base (prod.isPullback ..).flip).post P.chart P.chart_base =
      α.base (isoBundle.isPullback ..)


def mkStage (α : Op (ends p k n E l)) (ha : α.Strong (-jetDim n E l : ℤ))
    (norm : α.base (H.chart l) = teich.orient ..)
    (zero : l = 0 → ∃ h : BEquiv (ends p k n E l), α = h.op) : Stage p k n E l where
  α := α
  strong := ha
  matchChart := by
    intro T i o P
    have := (digitIso H.chart).isIso P
    let s := isoBundle.isPullback (l : ℕ∞) i o
    rw [← α.transport_post s (std4 P H.chart) (ha.rep.base s)
      (BEquiv.iso P.chart).proper rfl P.chart_base]
    rw [← norm]
    congr 1
    rw [Op.base_base]
    change α.base (std2 H.chart l T) = _

    rcases l.eq_zero_or_pos with h|h
    · obtain ⟨b,e⟩ := zero h
      rw [e, BEquiv.op_base,BEquiv.op_base]
    let r := std2 H.chart l T
    let hp := ha.rep.base r
    have e := (base_right (pull_left r P.a P.a_tgt) P.b P.b_src (H.ac h) hp α).trans
      (base_left r P.a P.a_tgt (acyclic_tgt (H.ac h)) hp α)
    simp only [P.a_src, P.b_tgt] at e
    exact e.symm


def initial : Stage p k n E 0 :=
  let b := BEquiv.iso (ends p k n E 0)
  mkStage H b.op (by rw [jetDim_zero]; exact (BEquiv.homotopy_iso (ends p k n E 0)).toStrong)
    ((b.op_base _).trans (H.zero _).symm) (fun _ => ⟨b,rfl⟩)


variable {m : ℕ}

abbrev lowMap (h : (m:ℕ∞) ≤ l) : isoJet p k n E l ⟶ isoJet p k n E m := lower h

def Step (h : (m:ℕ∞) ≤ l) (A : Stage p k n E m) (B : Stage p k n E l) : Prop :=
  ∃ β : Op (lowMap h),
    β.Strong (jetDim n E m - jetDim n E l : ℤ) ∧
    (0 < m → β.Homotopy (jetDim n E m - jetDim n E l : ℤ)) ∧
    A.α.thenAs β (lower_ends h) = B.α

lemma step_refl (A : Stage p k n E l) : Step le_rfl A A := by
  have aux (f : isoJet p k n E (l:ℕ∞) ⟶ _) (e : f = 𝟙 _)
      (w : f ≫ ends .. = ends ..) :
      ∃ β : Op f, β.Strong 0 ∧ (0 < l → β.Homotopy 0) ∧ A.α.thenAs β w = A.α := by
    subst f
    exact ⟨_, .unit _, fun _ => .unit _, A.α.thenAs_unit A.strong.rep⟩
  rw [Step, sub_self]
  exact aux _ lower_refl _


lemma Step.trans {r : ℕ} {h : (r:ℕ∞) ≤ m} {g : (m:ℕ∞) ≤ l}
    {A : Stage p k n E r} {B : Stage p k n E m} {C : Stage p k n E l}
    (s : Step h A B) (t : Step g B C) : Step (h.trans g) A C := by
  obtain ⟨β,hb,b,e⟩ := s
  obtain ⟨γ,hc,c,d⟩ := t
  have w : lowMap g ≫ lowMap h = (lowMap (h.trans g) : isoJet p k n E l ⟶ _) :=
    lower_lower ..
  rw [Step, ← sub_add_sub_cancel _ (jetDim n E m : ℤ)]
  refine ⟨_, hb.thenAs hc w,
    fun hr => (b hr).thenAs (c (hr.trans_le (by exact_mod_cast h))) w, ?_⟩
  rw [← Op.assoc _ _ _ A.strong.rep hb.rep hc.rep (lower_ends h) (lower_ends g), e,d]


lemma succLe (m : ℕ) : (m:ℕ∞) ≤ (m+1 : ℕ) := by exact_mod_cast Nat.le_succ m

include H

lemma someLower (m : ℕ) :
    ∃ β : Op (lowMap (p := p) (k := k) (n := n) (E := E) (succLe m)),
      β.Strong (-gaugeDim n E : ℤ) ∧ (0 < m → β.Homotopy (-gaugeDim n E : ℤ)) := by
  rcases m.eq_zero_or_pos with rfl|pos
  · obtain ⟨α,ha⟩ := H.one
    have e : ends p k n E 1 ≫ inv (ends p k n E 0) = lowMap (succLe 0) := by
      apply (cancel_mono (ends p k n E 0)).mp
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact (lower_ends _).symm
    have hb := (BEquiv.homotopy_iso _).toStrong.thenAs ha e
    rw [Int.zero_add] at hb
    exact ⟨_,hb,fun _ => by contradiction⟩
  · obtain ⟨β,hb⟩ := H.step pos
    exact ⟨β,hb.toStrong,fun _ => hb⟩

lemma successor (A : Stage p k n E m) : ∃ B, Step (succLe m) A B := by
  let w : lowMap (succLe m) ≫ ends p k n E m = ends .. := lower_ends _
  obtain ⟨β,hb,t⟩ := someLower H m
  have hs := (A.strong.thenAs hb w).base (H.chart (m+1))
  obtain ⟨q,nz,e⟩ := hs.normalize _ (H.span _)
  have hz := hb.smul_ne_zero nz
  refine ⟨mkStage H (A.α.thenAs (q • β) w) ?_ ?_ (by simp), ?_⟩
  · rw [jetDim_succ, Nat.cast_add (R := ℤ), neg_add]
    exact A.strong.thenAs hz w
  · rw [Op.thenAs_smul, Op.smul_base, e]
  · rw [Step, show (jetDim n E m : ℤ) - jetDim n E (m+1) = -gaugeDim n E by
      rw [jetDim_succ]; omega]
    exact ⟨_,hz,fun h => (t h).smul_ne_zero nz,rfl⟩


def stages (l : ℕ) : Stage p k n E l :=
  Nat.rec (initial H) (fun _ A => (successor H A).choose) l

lemma steps (h : (m:ℕ∞) ≤ l) : Step h (stages H m) (stages H l) := by
  induction l, show m ≤ l by exact_mod_cast h using Nat.le_induction with
  | base => exact step_refl _
  | succ l hl ih =>
    exact Step.trans (ih (by exact_mod_cast hl)) (successor H _).choose_spec


public theorem orientation_exists :
    ∃ _o : JetOrientation p k n E,
      JetOrientationLaws p k n E ∧ JetHomotopy p k n E ∧ JetDigitLaw p k n E := by
  let : JetOrientation p k n E := {
    ends := fun l => (stages H l).α
    lower := fun h => (steps H h).choose }
  refine ⟨inferInstance, ?_, ⟨fun hm h => (steps H h).choose_spec.2.1 hm⟩,
    ⟨fun P => (stages H _).matchChart P⟩⟩
  exact {
    strong := fun l => (stages H l).strong
    lower := fun h => (steps H h).choose_spec.1
    composite := fun h => (steps H h).choose_spec.2.2
  }

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
