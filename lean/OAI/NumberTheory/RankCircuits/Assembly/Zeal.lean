/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Tack
public import OAI.NumberTheory.RankCircuits.Assembly.Projection

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param ScaleSeq Filter

section
omit [PlaceAPI]

/-- Standard narrow-slot width range for macro applications. -/
@[trop_unfold] abbrev yard := QS 90000

/-- Uniform macroscopic calibration region. -/
@[trop_unfold] def Macro (ω : ℝˢ) (s : Slot) :=
  s.Good yard ∧ MF ω s ∧ s.ell ≺ 1

variable {ω : ℝˢ} {s : Slot} {n : ℕˢ}

theorem Macro.narrow (h : Macro ω s) : LeanBand s := by trop

private theorem Macro.weave (h : Macro ω s) :
    ∃ n : ℕˢ, Nonempty (HFin n) ∧ gS.Mod n ∧ ∀ i, Tack ω (s.sector (n:=n) i) := by
  let n := hnceil (s.ell / thread)
  have p : 0 ≤ s.ell / thread := by trop
  have k : s.ell / thread ≤ n ∧ (n:ℝˢ) < s.ell / thread + 1 := by
    unfold n
    standardize with p
    exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one p⟩
  have m : gS.Mod n := by trop
  refine ⟨n,?_,m,fun i => ⟨s.sector_good h.narrow.1 m i,?_⟩⟩
  · have a : 0 < (n:ℝˢ) := by trop
    standardize with a
    exact ⟨⟨0,by exact_mod_cast a⟩⟩
  · rw [s.sector_ell,s.sector_t]
    trop [s.sector_posn i]


@[internal] def aperture (s t : Slot) := hsqrt s.a / hsqrt t.a

variable {t : Slot}

lemma aperture_bounds (h : t ≤ s) :
    0 ≤ aperture s t ∧ aperture s t ≤ 1 ∧ 1-aperture s t ≤ s.ell := by
  have e := HB.subset.mp ((Slot.le_def ..).mp h).1
  have v : 1 - s.a / s.b ≤ s.ell := by
    standardize
    simpa [Band.ell] using Real.one_sub_inv_le_log_of_pos (div_pos s.pos' s.pos)
  have sq : aperture s t ^ 2 = s.a / t.a := by
    unfold aperture
    rw [div_pow,(trop_hsqrt _).2,(trop_hsqrt _).2,max_eq_left s.a_pos.le,
      max_eq_left t.a_pos.le]
  have a : 0 ≤ aperture s t := by unfold aperture; trop
  have lo : s.a / s.b ≤ s.a / t.a :=
    div_le_div_of_nonneg_left s.a_pos.le t.a_pos (t.lt.trans_le e.2).le
  have hi : s.a / t.a ≤ 1 := (div_le_one t.a_pos).mpr e.1
  have u : aperture s t ≤ 1 := by nlinarith only [a,sq,hi]
  exact ⟨a,u,by nlinarith only [a,u,v,sq,lo]⟩

lemma aperture_tiny (h : t ≤ s) (n : s.ell ≺ 1) :
    HasSt (aperture s t) 1 := by
  unfold HasSt; rw [EmbedStd.one]
  trop [aperture_bounds h]

lemma weak {G : Scale} {x y v : G.R} (e : x =ₐ[v] y) : x =ₐ[2] y := by trop

end

namespace Cab

variable {F : Cab z} {s t : Slot} {n : ℕˢ}


theorem PAS.through (r : F.PAS) (narrow : s.ell ≺ 1) (e : t ≤ s) (h : LeanBand t)
    (sh : Sheet z.rankR (F.sky t)) (p q : Param) :
    HasSt ((F.move t (std p.θ * hsqrt s.a) (std p)).nd
      (F.move t (std q.θ * hsqrt s.a) (std q))) (ρ z.rankR p q) := by
  let atp (u : Param) := HParam.shear (std u) (std u.θ * aperture s t - std u.θ)
  have near (u) : Near (atp u) u := by
    have := HParam.shear_near (near_std u)
      (((HasSt.of_std u.θ).mul (aperture_tiny e narrow)).sub (.of_std u.θ))
    simpa using this

  have k (u) : F.orbit t (atp u) = F.move t (std u.θ * hsqrt s.a) (std u) := by
    unfold atp
    rw [orbit_shear, ← add_mul,
      show HParam.θ (std u) = std u.θ by standardize; rfl,
      sub_add_cancel,mul_assoc,aperture,div_mul_cancel₀ _ (by trop)]
  rw [← k, ← k]
  exact r.near h sh (near p) (near q)

theorem orbit_eq (F : Cab z) (s) (p : Param) :
    F.orbit s (std p) = F.move s (std p.θ * hsqrt s.a) (std p) := by
  rw [orbit, show HParam.θ (std p) = std p.θ by standardize; rfl]

/-- Macroscopic full-width rigidity. -/
theorem Lit.macroscopic [SQ.Passage] [SQ.PassagePlus] (r : F.Lit) :
    ∀ᶠ ω in Swell, ∀ s, Macro ω s → Sheet z.rankR (F.sky s) := by
  filter_upwards [r.tack] with ω sharp
  intro s h p q
  obtain ⟨n,ne,m,hj⟩ := h.weave
  have speed := r.pas.short h.narrow
  apply ((has_sts (speed.finite p q)).eq (.ofReal _ _)).mp
  apply (sq_eq_sq₀ (speed.nonneg p q) (ρ_nonneg ..)).mp
  shadow_part Camp.main.G.R [speed.finite p q]
  rw [sky,sky,orbit_eq,orbit_eq]
  have d := (F.project_move (ns_std p) (std p.θ * hsqrt s.a)).squared
    (F.project_move (ns_std q) (std q.θ * hsqrt s.a)) h.narrow.1 m
  apply (weak d).trans
  · have : Testable (HFin n) := by rw [testable_iff_card,hcard_hFin]; trop only [m]
    apply mean_close
    · legal
    intro i
    rw [← St.cast_pow]
    exact (r.pas.through h.2.2 (s.sector_le i) (by trop [hj i]) (sharp _ (hj i)) p q).pow 2
