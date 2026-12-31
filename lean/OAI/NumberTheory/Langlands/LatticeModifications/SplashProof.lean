module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Splashes
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Range
import OAI.NumberTheory.Langlands.LatticeModifications.Eagle.Valid.Stock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Temper

/-!
# Annual earnings for one chip step

Pure ledger lemma. Root color z live at zero; unary license for
each axis to charge a chip; root already w chips along. Use a full
mixable tile with this starting toll to fill terminal layer.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

open PIT Supply Filter Cube

variable {I : Type} {M : Machine I} {r : PIT.Station I}
variable {σ ρ H : Type} [AddCommGroup H]
variable {L : Lamps M} {O : Orchard σ} {P : Orchard ρ} {R : P.Road O}
variable {q : Annual r L O H}

lemma License.asVoucher {Y : I → Tokens} {x : Button M Y} {j δ b}
    (h : q.License x R j δ b) : q.Voucher x R j δ b := by
  refine ⟨h.earns, fun c u v => ?_⟩
  obtain ⟨y, a, b, _⟩ := h.raises c u v
  exact ⟨_, a, b⟩

variable {D : ℕ} {Y : Fin D → I → Tokens} {x : ∀ j, Button M (Y j)}
variable {E : Battery M} {op : ∀ j, StepOp (Y j) E}

/-- Last-layer cubic applied to a full yaw tile. -/
lemma Ready.charging [WageKit] (ready : q.Ready) (mix : R.Mixable) (sound : P.Sound)
    {z δ f} (root : O.Live z 0) (chip : P.Live δ f)
    (big : P.dim < D) (w : ℕ)
    (plays : Plays r op x)
    (license : ∀ j, q.License (x j) R 0 δ f)
    {m : I → Marker} {A : Vtx D → I → Tokens}
    {h : H} (active : q.active h)
    (mark : ∀ v, ∃ a, OrdMark r a (A v) m)
    (later : ∀ u v i, Cube.Step u v i → Later r (A u) (Y i) (A v) m)
    (color : ∀ v, q.z h (A v) = z + (w + level v) • R.w δ) :
    PIT.Small r L m (fun i => tooth op
      (fun v => q.plate h ((w + level v) • R.pull f))
      (fun v => q.plate h (addC ((w + level v) • R.pull f) q.W))
      i (fun v => A v i) D) := by
  have live (n : ℕ) : O.Live (z + n • R.w δ) (n • R.pull f) := by
    simpa only [zero_add] using mix.toGood.live_nat ready.sound root chip n
  let T := R.full ⊤ ⊤ D q.W (z + w • R.w δ) (w • R.pull f) ⟨δ, f⟩
  have pair : T.Pairable :=
    mix.pairable_top sound ready.sound ready.window big (live w) chip
  have eq (v : Vtx D) : (w + level v) • R.pull f = T.a v := add_smul ..
  simp only [eq]
  have g := WageKit.ledger ready
  refine g.small (g.cubic R T pair (fun _ => h) A m ?_ op x plays ?_ D (Nat.zero_le _))
  · intro v _
    refine ⟨⟨⟨active, ?_⟩, mark v⟩, ?_⟩
    · rw [color]; exact (live _).wide
    · rw [color, add_smul, ← add_assoc]; rfl
  · intro j
    exact ⟨⟨δ, f⟩, 0, rfl, (license j).asVoucher,
      fun u v e _ => ⟨(add_zero h).symm, later _ _ _ e⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

end

/-!
# Cubical cost paid in one framed year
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

variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Cube Pillar Peak

variable {D : ℕ}
variable {m : I → Marker}

namespace Relief

variable (R : Turret)

/-- Exact-width marker in the year station. -/
lemma publish (trim : r.trim = RoleSpare r.U) {A x} (h : OrdMark r x A m)
    (w : ∀ᶠ i in r.U.f, (A i).width = x) :
    OrdMark (wide R r) x (A ∘ Prod.snd) (m ∘ Prod.snd) ∧
      (wide R r).temper (fun t => (A t.2).width) = r.here x := by
  have g : Approaches (wide R r).U (wide R r).F (fun t => (A t.2).width) x :=
    (Approaches.const h.white.supports).congr ((R.snd _).eventually
      (w.mono fun _ => Eq.symm))
  refine ⟨?_, ((wide R r).attained_of_approaches g).temper_eq⟩
  exact {
    white := h.white
    width := .from_approach g zero_le_one
    allowed := Turret.allowed_up h.allowed
    marked := (R.snd _).eventually h.marked
    gate := (R.snd _).eventually h.gate
    trim := .of_forall fun _ => show RoleSpare r.U A from trim ▸ h.trim
    plain := (R.snd _).eventually h.plain }

lemma publish_later {A Y B} (h : Annual.Later r A Y B m) :
    Annual.Later (wide R r) (A ∘ Prod.snd) (Y ∘ Prod.snd) (B ∘ Prod.snd) (m ∘ Prod.snd) :=
  ⟨⟨(R.snd _).eventually h.1.disj, (R.snd _).eventually h.1.before⟩, (R.snd _).eventually h.2⟩

variable {R} (w : Leaf r e R)

lemma rescale (u : R.Year I) (X : (L u.2).C) :
    ((w.lamp L u).ν X) = (L u.2).ν X / w.area u.1 :=
  div_mul_eq_mul_div ..

lemma year_good (abo : Aboard r L) (u : R.Year I) :
    (w.lamp L u).Good where
  rich := (abo.full _).rich
  unit_pos := by
    erw [Lamp.unit, rescale]
    exact div_pos (abo.full _).unit_pos (w.pos _)
  wr := (abo.full _).toGood.wr
  flat := (abo.full _).flat

abbrev aperture (R : Turret) (j : ℚ) : R.Aperture := (Sway.const _ j).drift

lemma portrait (j : ℚ) (sale : e.O.Sale) (A) :
    (w.annual Q sale).z (aperture R j) A =
      w.paint ((wide R r).temper (fun i => (A i).width), (j : ℝ)) := by
  rw [← show Drift.limitHom _ (aperture R j) = (j : ℝ) by simp [aperture]]
  rfl

variable (R)
def gyre {Y : I → Tokens} (x : Button M Y) :
    Button (R.machine M) (Y ∘ Prod.snd) := fun t => x t.2

/-- Year edges from Wheel edges. -/
def leveler {Y : Fin D → I → Tokens} {E : Battery M}
    (o : ∀ i, StepOp (Y i) E) (i) :
    StepOp (M := R.machine M) (Y i ∘ Prod.snd) (fun t => E t.2) :=
  fun t => o i t.2

end Relief

open Relief

variable (Q) (paint)
variable (T : Scope Ω) (k : T.R.Pick)
variable {Y : Fin D → I → Tokens} {E : Battery M}

abbrev notebook (e : Eagle s Ω) := (frame T).leaf e paint k
abbrev journal (sale : e.O.Sale) := (notebook paint T k e).annual Q sale

section
variable (sale : e.O.Sale) (d : Bool) (j : ℚ) (f : e.P.O.Fee) (w : ℕ)

/-- Tooth input, price lists. -/
abbrev beads (b : Bool) (v : Vtx D) :=
  let g := (w + level v) • e.via d f
  (journal Q paint T k sale).plate (aperture T.R j) (if b then addC g Q.W else g)

/-- Year smallness is exactly our estimate:
aperture represented by constant sequence, deadlines
definitionally read per cell; ν rescales. -/
lemma tide (o : ∀ i, StepOp (Y i) E) (A)
    (h : PIT.Small (wide T.R r) ((notebook paint T k e).lamp L) (m ∘ Prod.snd)
      (fun u => tooth (leveler T.R o)
        (beads Q paint T k sale d j f w false)
        (beads Q paint T k sale d j f w true)
        u (fun v => A v u.2) D)) :
    Splashes Q T k d j f w m A o := by
  unfold PIT.Small at h
  refine h.congr fun u => ?_
  erw [rescale, div_right_comm]
  rfl

end

variable {paint} {Q}

private lemma canvass (paint : Worth.Paint S r) (x y : Qty) (w n : ℕ) (j : ℝ) :
    paint (r.here (x + w • y + n • y), j) =
      paint (r.here x, j) + (w + n) • paint (r.here y, 0) := by
  rw [add_assoc, ← add_smul, map_add, map_nsmul, ← map_nsmul paint, ← map_add paint]
  exact congrArg paint (Prod.ext rfl (by change j = j + (w + n) • (0:ℝ); simp))

/-- Unary yaw mixable with exact color. Agents
licensed. The required Annual for the chosen
scope/pick is funded and hence Ready. -/
lemma Grant.splashes [Serre.Available.{0}] [WageKit] {offers}
    (G : Grant Q paint offers)
    {j : ℚ} {d : Bool} {x y f}
    (b : Broad e r paint x j) (yaw : Yaw Q d y f)
    (big : e.P.O.dim < D) {w : ℕ} {A}
    (p : Pool r (x + w • y) y m A Y)
    {o : ∀ i, StepOp (Y i) E} {btn : ∀ i, Button M (Y i)}
    (play : Plays r o btn)
    (agent : ∀ i, Q.Agent d (btn i) (Q.color d ((wing r s d).here y)) f) :
    Splashes Q T k d j f w m A o := by
  obtain ⟨sale, _, profit, inherit⟩ := G.funded.year _ k (frame_good T)
  have ready : (journal Q paint T k sale).Ready :=
    ⟨profit.valid, profit.usable.sound, .of_forall (year_good _ G.aboard)⟩
  have hp := here_nn r yaw.white.nonneg
  obtain ⟨_, _, move⟩ := G.bank.basic.eagle.hydrant G.hue.panels _
    yaw.live.wide _ (G.hue.color yaw.white.supports)
    (G.hue.ap _) (G.hue.left hp) (G.hue.right hp)
  obtain ⟨mix, rain⟩ := move d sale profit.usable
  apply tide Q paint T k sale
  refine ready.charging mix G.bank.basic.eagle.province.sound
    (profit.usable.free.live b.wide) yaw.live big w
    (op := leveler T.R o) (m := m ∘ Prod.snd)
    (x := fun i => gyre T.R (btn i)) ?_ ?_ (A := fun v => A v ∘ Prod.snd)
    (h := aperture T.R j) ?_ ?_ ?_ ?_
  · have ev := (T.R.snd r.U).eventually play
    exact ev
  · intro i
    exact inherit d (gyre T.R (btn i)) _ _ (.of_forall (fun _ => agent i)) _ _
  · change 0 < Drift.limitHom _ (aperture T.R j)
    simpa only [aperture, Sway.limit_drift, Sway.limit_const] using b.pos
  · exact fun v => ⟨_, (publish _ G.trim (p.ord v) (p.width v)).1⟩
  · exact fun _ _ _ e => publish_later _ (p.later e)
  · intro v
    rw [portrait, rain]
    simp only [Function.comp_apply]
    rw [(publish T.R G.trim (p.ord v) (p.width v)).2]
    exact canvass ..

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
