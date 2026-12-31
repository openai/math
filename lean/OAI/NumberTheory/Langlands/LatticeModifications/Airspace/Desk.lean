module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Trim

/-!
# Desk

Package of gradient map, budget class, selector fee and threshold.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Wall.Duo Campaign Filter _root_.Topology AG Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty}
  {a : Airspace s} {P : Dome (l.imprint hΩ) a.fan} {n : ℕ}


variable (a P) in
structure Desk where
  waves : (a.shape.Panel → ℝ) → P.Pic
  smul (r : ℝ) (v) : waves (r • v) = r • waves v
  G : P.Pic
  Φ : P.Fees
  δ : ℝ

abbrev imprintAction : MulAction (l.roster Unit).JAllᵐᵒᵖ (l.Imprint Ω) :=
  letI := (l.setting Unit).action
  inferInstanceAs (MulAction (Unit → l.J)ᵐᵒᵖ _)

abbrev diagonal {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F) :
    MulAction R.JAll C.duo.Strings := inferInstance

abbrev duoAction {S : Shape (l.roster Unit)} {C : Scene S l.field} :
    MulAction (l.roster Unit).JAll C.duo.Strings := diagonal C

attribute [local instance] imprintAction duoAction

abbrev Label (a : Airspace s) (hΩ : Ω.Nonempty) :=
  Sticker (l.imprint hΩ).plaques a.scene.duo.Strings

namespace Desk

variable (q : a.Desk P)

abbrev booth (n : ℕ) := P.booth q.waves (a.season n) q.G q.Φ q.δ

lemma ball : (q.booth n).ball = a.scene.duo.ball := rfl

abbrev Covers (t : ℝ) (w : a.shape.duo.Panel → ℝ) (j : ℝ) (d : P.Fees) : Prop :=
  t • q.G - P.gradient q.waves w j d ∈ P.M.special.gd.weak

variable [Roofs]

variable (n) in
structure Ask (t : ℝ) (w : a.shape.duo.Panel → ℝ) (j : ℝ) (d : P.Fees) (g : a.Label hΩ) : Prop where
  bright : a.Bright P n j d
  grad : q.Covers t w j d
  select (z) : ∀ x ∈ (a.season n).here, g z x < a.sticker P n j d z x →
    q.δ ≤ P.survey (a.season n) z x q.Φ
  low : g = (fun _ _ => 0) ∨ ∃ e, a.Bright P n j e ∧ g = a.sticker P n j e

variable {q} {t j : ℝ} {w : a.shape.duo.Panel → ℝ} {d : P.Fees} {g : a.Label hΩ}

lemma Ask.ready (h : q.Ask n t w j d g) :
    P.Ready (a.season n) q.waves q.G q.Φ q.δ t w j (a.flag P n j d) g where
  margin := h.bright.margin
  grad := by unfold Dome.gradient; rw [cl_flag]; exact h.grad
  select := h.select

lemma Covers.ask (c : q.Covers t w j d) (b : a.Bright P n j d)
    (sel : ∀ z, ∀ x ∈ (a.season n).here, q.δ ≤ P.survey (a.season n) z x q.Φ) :
    q.Ask n t w j d 0 :=
  ⟨b,c,fun z x h _ => sel z x h, Or.inl rfl⟩

lemma Covers.ask_trim (c : q.Covers t w j d) (b : a.Radiant P n j d)
    {e} (low : a.Bright P n j e)
    {δ} (h : |δ| ≤ 1) (sel : q.Φ = d - e) (le : q.δ ≤ δ) :
    q.Ask n t w j (d - a.flat P δ) (a.sticker P n j e) where
  bright := b.trim h
  grad := by unfold Covers Dome.gradient; rw [map_sub, cl_flat, sub_zero]; exact c
  select z x hx diff := by rw [sel]; exact le.trans (b.toCard.select _ hx diff)
  low := Or.inr ⟨_,low,rfl⟩

omit [Roofs] in
private lemma zero_regular (c) :
    Sticker.Regular (0 : a.Label hΩ) a.scene.duo.ball c where
  bounded := ⟨0, fun _ _ => (abs_zero (α := ℝ)).le⟩
  natural _ _ _ := rfl
  printed _ := continuous_const
  plateau _ _ _ _ _ _ := rfl
  patterned _ _ _ _ _ h := .of_forall fun _ _ _ =>
    show |0 - (0:ℝ)| ≤ _ by rw [sub_zero,abs_zero]; exact h.le

lemma regular (b : a.Beacon P n) :
    ∃ c, ∀ {q : a.Desk P} {t w j d g}, q.Ask n t w j d g →
      (a.sticker P n j d).Regular a.scene.duo.ball c ∧
      Sticker.Regular g a.scene.duo.ball c := by
  obtain ⟨_,_,_,e⟩ := b.fires
  obtain ⟨c,r⟩ := b.stationary.regular e
  refine ⟨c, ?_⟩
  intro q t w j d g ask
  refine ⟨r _ _ ask.bright.margin, ?_⟩
  rcases ask.low with rfl | ⟨_,low,rfl⟩
  · exact zero_regular _
  exact r _ _ low.margin

lemma Ask.trap [SteadyRoofs] [BrowseRoofs] (h : q.Ask n t w j d g) :
    (Dome.lamp (a.season n) w).Trap (a.sticker P n j d) := by
  obtain ⟨_,_,p,e⟩ := h.bright.fires
  exact Dome.trap_marker p e _ _ _

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
