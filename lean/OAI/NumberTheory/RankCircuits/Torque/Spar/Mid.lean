module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Sewn
public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Score

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


@[trop_unfold] abbrev gust := hsqrt (hsqrt packetLog)
@[trop_unfold] abbrev squall := hsqrt (hsqrt gust)
@[trop_unfold] abbrev fetch := Q 10000001

/-- Medium blade length. -/
structure Mid (s : Slot) (m : ℕˢ) : Prop where
  ready : Ready s
  dyad : TwoSize m
  width : pencilWidth * s.a * gust ≤ m ∧
    m ≤ 2 * (pencilWidth * s.a * gust)

variable {s : Slot} {m : ℕˢ}
lemma Ready.mid (r : Ready s) : ∃ m, Mid s m := by
  obtain ⟨m,d,w⟩ := Prism.two_near (x:=pencilWidth*s.a*gust) (by trop only [r.1])
  exact ⟨m,r,d,w⟩

lemma Ready.little (r : Ready s) : s.t ≺ s.a * hsqrt gust := by
  trop only [r.2.2]

namespace Mid
variable (r : Mid s m)
include r

lemma vol : Vol m := by trop only [r.width,r.ready.1]
lemma below : (m : ℝˢ) ≺ₐ[Q 1000000] volLong := by trop only [r.width,r.ready.1]
lemma cabin : m ∣ pencilWidthN * pencilWidthN := r.dyad.dvd_cabin r.vol

lemma teeth : comb ∣ m :=
  (TwoSize.qn _).dvd r.dyad (by trop only [r.width,r.ready.1])

omit r in
lemma fetch_id : hexp (hlog fetch) = fetch := by
  have p : 0 < fetch := by trop
  standardize with p; exact Real.exp_log p

omit r in
lemma blow : 0 < squall ∧ 1 ≺ squall ∧ squall ≤ Q 100000 := by
  trop only [show 1 ≺ packetLog ∧ 0 < packetLog ∧ packetLog ≺ Q 100000 from by trop]

def blade : Blade s m where
  ready := r.ready
  dyad := r.dyad
  teeth := r.teeth
  vol := r.vol
  w := hlog fetch
  θ := squall⁻¹
  one := by trop
  capacity := by rw [fetch_id]; trop
  slim := by trop only [blow]
  pos := by trop only [blow]
  inv := by rw [inv_inv]; exact blow.2.2
  slope := by trop only [r.ready.little,r.width]
  wide := by trop only [r.width]
  light := by trop only [r.width]


lemma reach {i : ℤˢ} (h : i * Pas.tick ≼ hsqrt s.a) :
    |(i : ℝˢ)| ≤ m * hexp r.blade.w := by
  change _ ≤ _ * hexp (hlog fetch)
  rw [fetch_id]
  trop only [h,r.ready.1,r.width]

lemma load {i : ℤˢ} (h : i * Pas.tick ≼ hsqrt s.a) :
    (i : ℝˢ) ≼ₐ[pasFuel] pencilWidth := by
  trop only [r.reach h,r.blade.capacity,r.vol]

lemma short {i : ℝˢ} (h : i ≼ volLong) :
    i * Pas.tick ≺ hsqrt s.a := by trop only [h,r.ready.1]

omit r in
lemma wave {i : ℤˢ} (h : i * Pas.tick ≼ hsqrt s.a) :
    phase s.a (drive * i) ≼ 1 := by
  rw [phase]; push_cast
  unfold Pas.tick at h
  trop only [h]
