/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Portamento
public import OAI.NumberTheory.RankCircuits.Harp.Mouthpiece

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

-- Keeping broad ambient instance hypotheses on theorems; can be superfluous.
set_option linter.unusedSectionVars false

/-- Actor matrix. -/
@[internal] def pickup {E : EC.Env} (r : Row) (v : Pole) (T : Pick E) : ActorMat E :=
  play (probeLine (oneRow E r v) T)

theorem pickup_varnish {E : EC.Env} (r : Row) (v : Pole) {T : Pick E} (j : Blue T) :
    Varnish E (pickup r v T) := by
  have k := j.shield (oneRow E r v)
  exact ⟨k.billed.lacquer le_rfl (by trop),(j.vivid _).ring.full,
    fun _ b => (k.gleams b.1).unitAt b.1⟩

def rawLeak (z : Archive) [z.Ukulele] (r : Row) (v : Pole) (T : Pick z.E) :=
  Loss.owe (z.driveActor (pickup r v T)) 0

theorem oneRow_pound (E : EC.Env) (r : Row) (d : ℕˢ) (v : Pole) :
    oneRow E r (pound d v) = d • oneRow E r v := by
  standardize
  funext b
  rw [Pi.smul_apply]
  change Rack.oneRow _ _ _ = d • Rack.oneRow _ _ _
  rw [Rack.oneRow_apply,Rack.oneRow_apply]
  simp only [Pi.smul_apply]
  simp [Finset.smul_sum,mul_smul]

theorem rawLeak_noise {r v} {T : Pick z.E} (j : Blue T) (F) :
    rawLeak z r v T F = z.noise (probeLine (oneRow z.E r v) T) F F := by
  rw [z.noise_sound (j.vivid _),rawLeak,Loss.owe_apply,min_self]; rfl

/-- Raw leakage of a probe at a multiple. A voucher of degree
twice the squared multiplier; no dew variables, no need for
leash bound. -/
theorem rawLeak_erode {X : z.Z.Pt} (gentle : z.Gentle X) (fits : X.Fits gS)
    {T : Pick z.E} (j : Blue T)
    {r v q} (p : z.PaidTap X (oneRow z.E r v) q)
    {d : ℕˢ} (m : gS.Mod (q * (d:ℝˢ)^2)) :
    (rawLeak z r (pound d v) T X).val ≤ₐ[gS.v]
      2 * (q * (d:ℝˢ)^2) * z.toot X (oneRow z.E r v) q := by
  let i : ℤˢ := ★((d:ℤ))
  let sq : ℤˢ → ℕˢ := fun x => 2*★(x.natAbs^2)
  let k := sq i
  have e : (k:ℝˢ) * q = 2 * (q * (d:ℝˢ)^2) := by
    unfold k sq i; standardize; simp; ring
  rw [← e, rawLeak_noise j, oneRow_pound,
    show d • oneRow z.E r v = i • oneRow z.E r v by unfold i; standardize; simp]
  refine Archive.static_erosion gentle fits p (voucher_probe_smul T _ _ _ i) (j.vivid _) ?_
  rw [e]
  trop only [m]

theorem standard_price {n : Type} [Fintype n] [DecidableEq n] {p : HPanel n} (b : NS p)
    {x : n → ℝ} (hx : x ≠ 0) :
    0 < p.price (std x) ∧ p.price (std x) ≼ 1 ∧ 1 ≼ p.price (std x) := by
  obtain ⟨p₀,h⟩ := b
  have q : 0 < std (p₀.price x) := by standardize; exact p₀.price_pos hx
  trop only [q,(h.pan_price (near_std x)).almost]

@[trop_unfold] abbrev floorRate (E : EC.Env) (r : Row) :=
  baseDensity E (rowLevel r) (rowBit r)

theorem Gilt.cost {r : Row} {d η} (n : Gilt z.E r d η) (v : Pole) (T) :
    z.rowQuery r v T η = topS.res ((2*η)⁻¹) • rawLeak z r v T := by
  have i := n.liter
  have f := n.fine
  rw [Archive.rowQuery,z.peep_literal _ _ (by trop),Archive.ping,tuning_eq (by trop [n.fine])]
  rfl

namespace Cruise.Presto
variable {R : Cruise z} (h : R.Presto)
include h

theorem gentle (side) {p} (b : NS p) : z.Gentle (R.ear side p) := by
  obtain ⟨_,u,_⟩ := h.played
  exact (u.node (ns_pan side b)).gentle.motion _

variable (side : Bool) {p : Pano z} (b : NS p)
    {v x} (tr : R.Rings v x) (hx : x ≠ 0) {T : Pick z.E}
include b tr hx

theorem paid :
    z.PaidTap (R.ear side p) (oneRow z.E (R.lane side) v) (floorRate z.E (R.lane side)) := by
  refine ⟨by trop, fun i => ?_⟩
  have n : Glint z.E (R.lane side) 1 (floorRate z.E (R.lane side)) := Glint.one
  have e := h.price tr n (priced_basic z.E (std i)) b
  rw [show pound 1 v = v by standardize; simp] at e
  unfold Archive.tap
  unfold Archive.rowQuery at e
  rtrop only [standard_price b hx,e]

theorem fee :
    z.toot (R.ear side p) (oneRow z.E (R.lane side) v) (floorRate z.E (R.lane side)) ≤
      5 * p.price (std x) := by
  let q := floorRate z.E (R.lane side)
  have f : Fine z.E (QS 1400) q := Glint.one.fine
  have n : Glint z.E (R.lane side) (octave z.E (peak z.E q 0))
      (octaveRate z.E q (peak z.E q 0)) := ⟨rfl, f.peak_fine⟩
  have e := h.price tr n (priced_basic z.E (std false)) b
  rw [Archive.rowQuery,oneRow_pound] at e
  unfold Archive.toot up Archive.tap
  dsimp only [q] at e
  xrtrop only [standard_price b hx,e]

theorem cover (j : Blue T) {d : ℕˢ} (m : floorRate z.E (R.lane side) * (d:ℝˢ)^2 ≼ 1) :
    (rawLeak z (R.lane side) (pound d v) T (R.ear side p)).val ≤ₐ[gS.v]
      10 * p.price (std x) * (floorRate z.E (R.lane side) * (d:ℝˢ)^2) := by
  have k : (R.ear side p).Fits gS := by
    obtain ⟨_,u,_⟩ := h.played
    exact ⟨_,by rtrop,(Arena.Obj.Iso.box ..).mpr (u.node (ns_pan side b)).visored⟩
  have e := rawLeak_erode (h.gentle side b) k j (h.paid side b tr hx)
    (d:=d) (by trop only [m])
  refine e.trans (.of_le ?_)
  refine (mul_le_mul_of_nonneg_left (h.fee side b tr hx) (by trop)).trans ?_
  exact le_of_eq (by ring)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise.Presto
