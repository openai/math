module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Strip
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Neutral
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.ScopeExists
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bitscope

/-! Scope adapters to test shields. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism

open Pane Filter

variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}
variable (p : Prism A d) {q : ℕ → Grid}

/-- Shield implies pick test. -/
lemma test_gap (T : Scope μ Ω) (k : T.R.Pick) {x : ℝ}
    (h : Pane.Shield p.M p.L μ Ω q x) :
    p.PickGap T q k x := by
  intro _ s
  exact T.in_scan k (h s)

/-- All pick tests imply shield. -/
lemma test_all (add : Mask.Add μ) (nn : ∀ a, 0 ≤ μ a) (pos : 0 < μ Ω)
    {x : ℝ} (h : ∀ (T : Scope μ Ω) (k), p.PickGap T q k x)
    (R : A) (le : Mask.lit μ (Mask.bits R) ≤ Mask.lit μ (Mask.bits Ω)) :
    Pane.Shield p.M p.L μ R q x := by
  have fall : scan μ R ≤ scan μ Ω := by
    intro _ s
    exact (show ∀ᶠ _ in atTop, _ from s).mono fun _ hi => le hi
  intro _ s
  apply fall
  exact Scope.scan_induction add nn pos fun T k => h T k s

lemma test_plays {c : Clock} {j : ℚ} (tim : c.Timed j q)
    {r : ℝ}
    (h : Plays (scan μ Ω) (fun _ => p.M)
      (fun z => (q z.1).strip (p.L z.2)) (fun z => μ z.2) r)
    (T : Scope μ Ω) (k : T.R.Pick) :
    p.PickPlays c T j k := by
  have go := T.in_scan k
  have eq : ∀ᶠ t in T.R.U.f,
      (q t.1).strip (p.L (T.mask k t)) = p.edge c j (T.mask k t) t.1 := by
    filter_upwards [T.season.eventually (tim.ask.and tim.pins)] with t g
    funext
    rw [Grid.strip, g.1, g.2.2]
    rfl
  refine ⟨r, ⟨⟨?_⟩, go.eventually h.pos, ?_⟩⟩
  · intro s t l
    filter_upwards [eq, go.eventually (h.chop s t l)] with u e hu
    rw [← e]; exact hu
  · intro s t l
    refine ((h.lengths s t l).comp go).congr' ?_
    filter_upwards [eq] with u e
    rw [← e]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism

end

/-!
# From lens estimates to pick tests

Players in the shield induction are concise: callers (precise
speakers) at broad widths. They may pay arbitrary valid tolls.
At timed grid q targeting positive aperture j, all play; all are
fenced, also at lower apertures. There's a rough shield at least
at the cost of the toll. To get a paid view it will suffice
to get arbitrarily short shields (for all chips at high depth
in a fee chain). These assertions are proved by toll comparison
to free view and the scope scanning principle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Worth LongBridge

variable (Q)

abbrev ship (d : Bool) (f : e.P.O.Fee) := plateGlass Q (e.toll d f)

/-- Pick-level facts about a ship. -/
structure Helm (a : Client M) (d : Bool) (f : e.P.O.Fee) (j : ℚ)
    (q : ℕ → Pane.Grid) : Prop where
  fly : ∃ m, Fly Q a m
  valid : e.P.O.Valid f
  fence : ∀ i ∈ Set.Ioc 0 j, (ship Q d f a).Fenced (mass Ω) i
  plays (T : Clerk.Scope Ω) (k : T.R.Pick) : (ship Q d f a).PickPlays (clock e) T j k
  prior (T : Clerk.Scope Ω) (k : T.R.Pick) {H : ℝ} :
    0 ≤ H → (∀ z, e.toll d f z ≤ H) → (ship Q d f a).PickGap T q k H

variable {Q}

/-- Speaker at precise width. Mass can vanish! -/
def Caller (r : PIT.Station I) (x : Qty) (a : Client M) : Prop :=
  (∃ m c, Speaking r x a m c) ∧ Precise r x a

namespace Grant

variable [LengthComplete (window Q).dial.D] [PrintingKit]
variable {offers : e.O.Sale → Prop} (G : Grant Q paint offers)
include G

variable {a : Client M} {x : Qty} (d : Bool) {f} (hf : e.P.O.Valid f)
variable {j : ℚ} {q} (tim : (clock e).Timed j q)
variable (b : Broad e r paint x j)
include b

lemma pilot {m c} (y : Speaking r x a m c) (p : Precise r x a) :
    ∃ w, Menu e paint x j (c / Q.W) w ∧
      Pane.View (lens Q a d 0).M (lens Q a d 0).L (mass Ω) w := by
  obtain ⟨_, z⟩ := G.bank.twins y
  obtain ⟨w, h⟩ := G.bank.menu G.hue G.pos b z p.obs_eq
  exact ⟨w, h, G.bank.free_view d G.hue b h z p.obs_eq⟩

include hf tim

/-- At *any* positive rational broad aperture, at *any*
valid toll and *every* caller, ready to apply chamber transfer.
First View for free; then Fence/Plays and rough shield by toll. -/
lemma helm (z : Caller r x a) : Helm Q a d f j q := by
  obtain ⟨⟨_, _, y⟩, p⟩ := z
  obtain ⟨w, h, v⟩ := G.pilot d b y p
  have ok : w.ok j := ⟨b.pos.le, h.endpt.ge⟩
  have u := G.bank.fly y
  have l := G.bank.silver u d hf
  obtain ⟨_, hn, bd⟩ := (toll_small (d := d) G.bank.basic.eagle hf).bound
  have t := G.bank.toll u d hf hn bd
  refine ⟨⟨_, u⟩, hf, ?_, ?_, ?_⟩
  · intro i hi
    have oi : w.ok i := ⟨by exact_mod_cast hi.1.le, le_trans (by exact_mod_cast hi.2) ok.2⟩
    exact ⟨G.bank.built u d hf, w, oi, t.fenced l v.toFenced⟩
  · exact (ship Q d f a).test_plays tim (t.strip_plays l v ok Ω tim.zoom)
  · intro T k H hn bd
    exact (ship Q d f a).test_gap T k
      ((G.bank.toll u d hf hn bd).shield l v Ω ok tim.zoom le_rfl)

/-- And if all positive pick tests pass we already get
paid View with broad price menu. -/
lemma paid {m c} (y : Speaking r x a m c) (p : Precise r x a)
    (gaps : ∀ (T : Clerk.Scope Ω) (k : T.R.Pick) (ε : ℝ), 0 < ε →
      (ship Q d f a).PickGap T q k ε) :
    ∃ w, Menu e paint x j (c / Q.W) w ∧ (ship Q d f a).film.View (mass Ω) w := by
  obtain ⟨w, h, v⟩ := G.pilot d b y p
  have u := G.bank.fly y
  obtain ⟨_, hn, bd⟩ := (toll_small (d := d) G.bank.basic.eagle hf).bound
  have t := G.bank.toll u d hf hn bd
  have zoom : Pane.Zoom w.J q := h.endpt.symm ▸ tim.zoom
  refine ⟨w, h, t.unlock (G.bank.silver u d hf) v (fun K => G.bank.convex u d hf K w)
    zoom zero_lt_one ?_⟩
  intro R ε he _
  exact (ship Q d f a).test_all (mass_add Ω) (mass_nonneg Ω) G.pos
    (fun T k => gaps T k ε he) R (lit_offset _ _)

end Grant
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
