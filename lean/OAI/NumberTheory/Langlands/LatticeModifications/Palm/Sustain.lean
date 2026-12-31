module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Sustain.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Illuminate
public import OAI.NumberTheory.Langlands.LatticeModifications.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.SplicePile
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.RotorLight
import OAI.NumberTheory.Langlands.BookUtil

/-!
# Sustained part via matching beams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open DG Lab Probe _root_.CategoryTheory _root_.Filter Keel

variable {I σ ι : Type} {U : UFrame I} {L : Lab ι} {d : σ → ℕ}
  {A : Scene L} {m : Seal.Mode}

section

variable [SealLaw] [PricingAPI] [PrismLaw] [Fintype σ] {M : Metal}

theorem beam_at {D : DGCat.{0}} [Stable D]
    {s : Stencil σ ι} {R : Roll A.seed (Line ℚ d) M.C.Obj}
    {p : (ι → ℂ) → Price D.triCat} {g : A.seed.Rep D.Obj}
    (h : A.Ready) (c : s.Covers L) (t : M.Good)
    (u : (M.portrait d).Positive R)
    (x : ProbeBeam L s R (A.sec m).P.price (A.gen m) 1)
    (y : ProbeBeam L s R p g 1)
    (done : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z)) :
    A.At m p g 1 (A.go m p g) := by
  obtain ⟨j, v, w⟩ := x
  obtain ⟨k, v', w'⟩ := y
  have ok (z : ι → ℂ) :
      ∃ r, z ∈ L.tube → r ∈ (orthant σ).tube ∧ s.route r = z := by
    by_cases hz : z ∈ L.tube
    · obtain ⟨r, a, b⟩ := c hz
      exact ⟨r, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun e => (hz e).elim⟩
  choose r hr using ok
  refine (h.lift done (q := fun z => M.tariff t d (r z))
      (d := k) (s := 1) (F := j) ?_ ?_ ?_).1
  · intro z _
    have e := Probe.complete d ⟨M.price, t.complete⟩ (r z)
    exact ⟨fun _ => e.direct, fun _ => e.inverse⟩
  · intro z hz
    obtain ⟨a, b⟩ := hr z hz
    have e := (v' a (b.symm ▸ hz)).shows t
    rw [b] at e
    exact e
  · rw [one_mul]
    refine ⟨(PrismLaw.clean d t).unique u w w', ?_⟩
    intro z hz
    obtain ⟨a, b⟩ := hr z hz
    have e := (v a (b.symm ▸ hz)).shows t
    rw [b] at e
    exact e

end

set_option backward.isDefEq.respectTransparency.types false in
theorem quiet_issue {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
    {G H : Graph} {x : ∀ i, (G.box H).Rep (C i).Obj}
    (v : K.Valid) (t : K.Thin) (h : ∀ᶠ i in U.f, (x i).Quiet) :
    (K.issue x).Quiet := by
  unfold BUP.issue
  split
  case isFalse =>
    intros _ _ _ _ _ _
    rfl
  case isTrue =>
    intro a b _ _ e f
    dsimp only [Graph.Rep.post]
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply (v.evExact t).map_eq
    filter_upwards [h] with i hi
    simpa [BUP.RepBulk.load] using! hi e f

variable {B : Catalog U L} {b b' : ℕ}

variable [Fintype σ]

section

variable {G : Graph} {H : I → Heart} {s : Stencil σ ι}
  {x : ∀ i, G.Rep (B.C i).Obj}
  {r : ∀ i, Roll G (Line ℚ d) (H i).C} {Y : ∀ i, Mint (H i)}

def Along (B : Catalog U L) (x : ∀ i, G.Rep (B.C i).Obj) (s : Stencil σ ι)
    (r : ∀ i, Roll G (Line ℚ d) (H i).C)
    (Y : ∀ i, Mint (H i)) : Prop :=
  ∀ᶠ i in U.f, ∃ v l, Light.Softly (B.A i) l v (B.scale i) ∧
    Light.Draws l ((r i).post (Y i).up) (x i) ∧
    ∀ z, v.route z = B.path i (s.route z)

private lemma arrayed (a : B.Stock b) (h : Along B x s r Y) (y : ∀ i, (Y i).Good 1) :
    ∃ j, Light.Arrayed B j s 1 ∧ ∀ᶠ i in U.f,
      Light.Draws (j i) ((r i).post (Y i).up) (x i) := by
  classical
  let P (i) (l : Light (B.C i) (Y i).metal d) : Prop :=
    Light.Draws l ((r i).post (Y i).up) (x i) ∧
    ∀ w, s.Soft L w → Light.Pays (B.A i) l (B.path i (s.route w)) w (B.scale i)
  let j (i) := Classical.epsilon (P i)
  have p : ∀ᶠ i in U.f, P i (j i) := by
    filter_upwards [h, a.lot] with i hi m
    apply Classical.epsilon_spec
    obtain ⟨v, l, b, c, hv⟩ := hi
    exact ⟨l, c, fun w hw => hv w ▸ b (hw.map m.safe hv)⟩
  refine ⟨j, fun {w} hw hz => ?_, p.mono fun _ m => m.1⟩
  exact Light.Marquee.one (fun i => (y i).metal)
    (L.tube_subset_ctube hz) hw <| p.mono fun _ m => m.2 w (Stencil.soft hw hz)

end

variable [SealLaw] [PackLaw] [PrismLaw] [PileLaw] [Serre.Available.{0}]
  {H : I → Heart} {J : Heart} {s : Stencil σ ι}

theorem sustain
    {x : ∀ i, (yard.box A.seed).Rep (B.C i).Obj}
    {r : ∀ i, Roll (yard.box A.seed) (Line ℚ d) (H i).C}
    {S : Roll (yard.box A.seed) (Line ℚ d) J.C}
    {R : Roll A.seed (Line ℚ d) J.C}
    {E : AF J.C (Heart.step U H).C}
    {Y : ∀ i, Mint (H i)}
    (ax : A.Ready) (av : (A.sec m).P.Bench b') (bs : B.Stock b)
    (c : s.Covers L)
    (f : (A.sec m).Feeds (A.gen m) s R 1)
    (h : Along B x s r Y)
    (quiet : ∀ᶠ i in U.f, (x i).Quiet)
    (band : ∀ v, B.Band (fun i => (x i).obj v))
    (t : Tack R S) (coils : Heart.Coils U E S r)
    (high : R.High)
    (k : ∀ v u, S.live v u → ∀ᶠ i in U.f, (r i).live v u)
    (e : E.Scales 1) (y : ∀ i, (Y i).Good 1) :
    Sustain A m B x := by
  have a := bs.inPrint
  have := bs.ci
  have q : (B.bup.issue x).Quiet := quiet_issue a.valid a.thin quiet
  obtain ⟨j, ar, dr⟩ := arrayed bs h y
  obtain ⟨P, pl⟩ := PileLaw.pile U Y y
  have pg := pl.good.pull_one e
  have shi : S.High := fun (n, p) => (high p).mono fun _ l => t.live n l
  have sp := Light.Splice.of_coils pl coils dr k
  obtain ⟨iss, draw⟩ := ar.illuminate a c sp shi band
  let Y' := P.mint.pull E
  obtain ⟨g, sustain, drg⟩ := steady_assignment q pg.metal c (ar.shines a)
    (t.post Y'.up) high
    ⟨shi, fun _ => (Y'.lift _).property⟩ draw
  refine ⟨iss, q, _, g, sustain, beam_at (R := R.post Y'.up) ax c pg.metal
    ⟨high, fun _ => (Y'.lift _).property⟩ (f.beam av pg)
    ⟨_, ar.shines a, drg⟩ (fun _ hz => m.complete (a.complete hz))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
