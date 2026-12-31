module

public import OAI.NumberTheory.Langlands.Reed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Grid
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-!
# Panel of candidate letters and monitoring program
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage


/-- Temperature of tags at positive sensor score scale. -/
def temp (N : ℕ) := (√(log N))⁻¹

lemma temp_nonneg (N : ℕ) : 0 ≤ temp N := by unfold temp; positivity

section

variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N]

structure Panel (D : L.Sensor N) where
  count : ℕ
  ℓ : Fin count → Nat.Primes
  m : ℕ
  [ne : NeZero m]

namespace Panel

attribute [instance] ne

variable {D : L.Sensor N} (P : Panel D)

abbrev Letter (i : Fin P.count) : Alphabet := circle (P.ℓ i)

abbrev Box : Alphabet := Bed D.W N P.m

abbrev port : Port D.carrier P.Box := frame D.W N P.m

abbrev Mask : Alphabet := Lab.fpi P.Letter
abbrev StageBox := P.Box.prod P.Mask

def sieve : Sieve P.Box P.count := filterDigits D.W N P.m P.ℓ

abbrev gate : Fin P.count → Perm P.StageBox := P.sieve.gate

structure Sized (F : ℝ) : Prop where
  inj : Function.Injective P.ℓ
  divides : ∀ i, (P.ℓ i).val ∣ P.m
  simple : ∀ i, (P.m / (P.ℓ i)).Coprime (P.ℓ i)
  nm : N ≤ 2 * P.m
  mn : P.m ≤ 2 * N
  cost : ∀ i, log (Nat.card (P.Letter i)) ≤ exp F

variable (a : Tone D) (s : Side) (b : Band)

def bar (n : Node) : (L.slot s b).Flag P.Box :=
  (L.slot s b).run P.port (a.note s b n)

lemma bar_after (r : Reed) :
    P.bar a s b (.after r) = P.bar a s b r.before + P.bar a s b (.reed r) := by
  rw [bar, Tone.note_after, Rack.run_add]; rfl

lemma bar_reed (r : Reed) :
    P.bar a s b (.reed r) = (L.slot s b).run (.left _ _) (a.reed s b r) := by
  rw [bar, Tone.note_reed, ← Rack.run_trans, port, frame_left]

def pad := P.bar a s b .whole

def button (i : Fin P.count) : (L.slot s b).Flag (P.Letter i) :=
  (L.slot s b).play (L.thermal _ (temp N))

def blanket : L.S.Flag P.Mask := L.thermal _ (temp N)

def monitor : Fin (P.count+1) → (L.slot s b).Flag P.StageBox :=
  mirror P.gate ((L.slot s b).adjoin (P.pad a s b) P.blanket)

lemma monitor_zero :
    P.monitor a s b 0 = (L.slot s b).adjoin (P.pad a s b) P.blanket := rfl

lemma monitor_step (i : Fin P.count) :
    P.monitor a s b i.succ =
      cmid (P.monitor a s b i.castSucc) (rename (P.gate i) (P.monitor a s b i.castSucc)) :=
  rfl

lemma monitor_check (i : Fin P.count) :
    P.monitor a s b i.castSucc = P.sieve.check L.C (temp N) (P.pad a s b) i := rfl

/-- Monitoring loss specifically on the coarse root, low. -/
def loss (i : Fin P.count) : ℝ :=
  P.sieve.loss L.C (temp N) (P.pad (.bass _) .low b) i

lemma loss_nonneg (i : Fin P.count) : 0 ≤ P.loss b i := dist_nonneg

variable {b} {K n : ℕ} [NeZero n] {F : ℝ}

lemma centered_monitor (h : L.F.SlotLaw) (hc : L.C.Valid)
    (hd : D.Good K F n) (hb : FitsBand F b) (i : Fin (P.count+1)) :
    L.F.Centered (P.monitor a s b i) := by
  induction i using Fin.induction with
  | zero =>
      have p : L.F.Centered (P.pad a s b) := (a.centered s h hd hb _).run P.port
      have w : L.F.Centered ((L.slot s b).play P.blanket) :=
        L.F.centered_play _ _ (hc.mean_thermal _ _)
      exact (p.run _).add (w.run _) h
  | succ i ih =>
      rw [monitor_step, cmid, rename]
      exact (ih.add (ih.run _) h).scale (by norm_num)

lemma losses [EN.ReadingComparisonResults] (hc : L.C.Valid)
    (hd : D.Good K F n) (hb : FitsBand F b) (hp : P.Sized F) :
    ∑ i, P.loss b i ^ 2 ≤ 4 * (K * √(F / log N) + temp N * (2 * √nineCost)) ^ 2 := by
  let B := L.slot .low b
  let r := pilot D.W N P.m
  let y := P.pad (.bass _) .low b
  refine (P.sieve.losses L.C (temp N) y hc (temp_nonneg _) r (filter_coherent _ _ _ _)).trans ?_
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ _) (by norm_num)
  let q := (Port.right D.W (circle N)).trans P.port
  refine (dist_triangle _ (B.play (L.C.tag q (temp N))) _).trans (add_le_add ?_ ?_)
  · unfold q y pad bar
    rw [Climate.tag_trans, Screen.play_run, Rack.dist_run]; exact hd.close hb
  · rw [Screen.dist_play]
    exact (mul_le_of_le_one_left dist_nonneg B.rank_le_one).trans
      (compare_grid _ _ _ hc (temp_nonneg _) hp.nm hp.mn)

end Panel

/-- Compatibility needed from a low pad matching a high root. -/
def Tone.Tuned {D : L.Sensor N} (a : Tone D) (K : ℕ) (F : ℝ) (b : Band) : Prop :=
  a.t = false ∧ D.Shears K F .low b a.key

end

open Logic.Langlands.Pulse

variable [Scope] [Clock]
  {M : Mission} {L : ∀ [Tick], Stage M} {N : ∀ [Tick], ℕ} [∀ [Tick], NeZero N]
  {D : ∀ [Tick], L.Sensor N}

/-- Flatness output for a low slot, expressed as detachment of programs. -/
structure Flat (P : ∀ [Tick], Panel D) (b : ∀ [Tick], Band) : Prop where
  note (a : ∀ [Tick], Tone D) (m : Node) : Detached (a.note .low b m)
  monitor (i : ∀ [Tick], Fin (P.count+1)) : Detached (P.monitor (.bass _) .low b i)

variable {P : ∀ [Tick], Panel D} {b : ∀ [Tick], Band}

lemma Flat.bar (h : Flat P b) (a : ∀ [Tick], Tone D) (m : Node) :
    Detached (P.bar a .low b m) :=
  (h.note a m).run P.port

lemma Flat.pad (h : Flat P b) (a : ∀ [Tick], Tone D) :
    Detached (P.pad a .low b) :=
  h.bar a _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
