/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Tide
public import OAI.NumberTheory.RankCircuits.Freeze.Glowstick
public import OAI.NumberTheory.RankCircuits.Freeze.Refraction
public import OAI.NumberTheory.RankCircuits.SPD.Charge
public import OAI.NumberTheory.RankCircuits.Archive.Palette
public import OAI.NumberTheory.RankCircuits.Leaf.Normal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Harp

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

/-- Direction constant in standard basis. -/
@[internal] def idir {E} (v : Dot E → ℤ) : Dir E := ★(v)

theorem idir_spike {E} (i : Dot E) :
    idir (Pi.single i 1) = spike (std i) := by standardize; rfl

/-- Angular value at a frequency. -/
@[internal] def phase (u : ℝˢ) (j : ℤˢ) : ℝˢ :=
  (j:ℝˢ) / shearBase / hsqrt u

def antiTest {n : Type} [DecidableEq n] : Panel n := ⟨-1,1,1⟩

/-- Main-wharf marker parameter. -/
abbrev Dome (E : EC.Env) := HPanel (Dot E)


/-- Low signal. Contractive tilt. -/
def Remote (T : Torch z) (Y : Dome z.E → (wharf z s).Pt) :=
  ∀ ⦃p q : Dome z.E⦄, NS p → NS q →
    ∀ j : ℤˢ, phase s.a j ≼ 1 →
      (T.dock s le_rfl (T.rock (iconst _ j)) (Y p)).d (Y q) ≤ₐ[2]
        Camp.main.G.res (hdist (p.chamber (phase s.a j)) (q.chamber 0))

variable [PlaceAPI]

/-- Main signal (precision `Camp.main.G`, normalized by volume). -/
structure Beacon (T : Torch z) (Y : Dome z.E → (wharf z s).Pt) : Prop where
  /-- Isometry. -/
  mirror : HMirror Y
  ui : ∀ ⦃p q⦄, NS p → NS q → (Y p).UI (Y q)
  anti (x : ℝ) :
    (Y 0).tail (Y (std antiTest)) (Camp.main.G.ofReal x) =ₐ[2]
      Camp.main.G.ofReal (Normal.tail (Real.sqrt 2) x)
  calibrated (v : Dot z.E → ℤ) (hv : v ≠ 0) {t} : Blue t →
    HCalibrated Y (std (fun i => (v i : ℝ))) (T.tide s (test T.c (idir v) t))
  /-- Jitter & ladder estimates. -/
  paid (hs : z.main.Live s) : ∀ ⦃p : Dome z.E⦄, NS p →
    ∀ r, r ∣ masterN z.E → T.heat r ≼ 1 →
      (T.reef hs).Paid (Y p) r (Camp.main.G.res (chill + (20 * p.swap.charge) * T.heat r))

theorem Beacon.single {T : Torch z} {Y : Dome z.E → (wharf z s).Pt}
    (h : Beacon T Y) (i : Dot z.E) {t} (ht : Blue t) :
    HCalibrated Y (std (Pi.single i 1))
      (T.tide s (test T.c (spike (std i)) t)) := by
  have k := h.calibrated (Pi.single i 1) (by simp) ht
  have e : (fun j => (((Pi.single i 1 : Dot z.E → ℤ) j):ℝ)) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rwa [e,idir_spike] at k

omit [PlaceAPI] in
theorem charge_rate {E} {p : Dome E} (hp : NS p) : p.charge ≼ 1 ∧ 1 ≼ p.charge := by
  have : Nonempty (Dot E) := ⟨⟨0,E.r_pos⟩⟩
  obtain ⟨p₀,h⟩ := hp
  have pp : 0 < std p₀.charge := by standardize; exact p₀.charge_pos
  constructor <;> trop [h.pan_charge.almost]

theorem Beacon.banked {T : Torch z} {Y : Dome z.E → (wharf z s).Pt}
    (h : Beacon T Y) (hs : z.main.Live s) :
    ∀ ⦃p : Dome z.E⦄, NS p → (T.reef hs).Banked T (Y p) := by
  intro p hp
  refine ⟨by trop,20 * p.swap.charge,by trop,by trop [charge_rate hp.pan_swap],
    fun r hr he => h.paid hs hp r hr ?_⟩
  trop [T.heat_unfold r,T.heat_eq]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
