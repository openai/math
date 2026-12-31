module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Panel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Segment
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Shear
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-!
# Extracting letters

For a tuned pad versus a letter button, obtain agreement
of all tests under controlled shifts up to the monitoring loss.
One direction by stability under the letter-to-pad shear.
The other via the coarse root pad using the pad-to-pad shear,
then the coarse root extraction loss.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Logic.Langlands.Pulse Stage


variable [Scope] [Clock]

lemma on_rename {R : ∀ [Tick], Rack} {A : ∀ [Tick], Alphabet}
    (g : ∀ [Tick], Perm A) {x y z : ∀ [Tick], R.Flag A}
    (hx : Hazy x (rename g x)) (hy : Hazy y (rename g y)) (e : Hazy z (x+y)) :
    Hazy z (rename g z) := by
  refine e.trans ((hx.plus hy).trans (Hazy.trans ?_
    (show Hazy (rename g (x+y)) (rename g z) from e.symm.run _)))
  apply hazy_of_eq; pulse; rw [rename_add]

variable {M : Mission} {L : ∀ [Tick], Stage M} {N : ∀ [Tick], ℕ} [∀ [Tick], NeZero N]
  {D : ∀ [Tick], L.Sensor N}

namespace Panel

open Analysis.Langlands

/-- Standing conditions to extract a letter. -/
structure Ready (P : ∀ [Tick], Panel D) (b : ∀ [Tick], Band) (K : ℕ)
    (F : ∀ [Tick], ℝ) : Prop where
  kit : Often (L.F.SlotLaw ∧ L.C.Valid)
  sensor : Often (∃ n : ℕ, ∃ _ : NeZero n, D.Good K F n)
  band : Often (FitsBand F b)
  sized : Often (P.Sized F)
  small : ink (K / √F) = 0
  flat : Flat P b

variable {P : ∀ [Tick], Panel D} {b : ∀ [Tick], Band} {K : ℕ}
  {F : ∀ [Tick], ℝ}
  {a : ∀ [Tick], Tone D}

private lemma stack_sum (hf : Flat P b)
    (a c : ∀ [Tick], Tone D) (r : Reed) :
    let z : ∀ [Tick], Node → _ := fun m => stack (P.bar a .low b m) (P.bar c .low b m)
    Hazy (z (.after r)) (z r.before + z (.reed r)) := by
  have e (d : ∀ [Tick], Tone D) : Hazy (P.bar d .low b (.after r))
      (P.bar d .low b r.before + P.bar d .low b (.reed r)) := by
    apply hazy_of_eq; pulse; rw [bar_after]
  refine Hazy.trans ?_ (stack_add_hazy (hf.bar a r.before) (hf.bar a (.reed r))
    ((hf.bar a (.after r)).congr (e a))
    (hf.bar c r.before).tame (hf.bar c (.reed r)).tame)
  exact ((e a).run _).plus ((e c).run _)

/-- Gate for all shifts, via paired leaves and flat regrouping. -/
lemma twin_gate (h : Ready P b K F) (ht : Often (a.Tuned K F b)) :
    ∃ g : ∀ [Tick], Perm (D.W.prod D.W),
      let z : ∀ [Tick], (L.slot .low b).Flag (P.Box.prod P.Box) :=
        stack (P.pad a .low b) (P.pad (.bass _) .low b)
      Hazy z (rename (twin _ _ _ g) z) := by
  let z : ∀ [Tick], Node → (L.slot .low b).Flag (P.Box.prod P.Box) :=
    fun m => stack (P.bar a .low b m) (P.bar (.bass _) .low b m)
  have step : Often (∃ g,
      let cost := fun m => dist (z m) (rename (twin _ _ _ g) (z m))
      cost .code ≤ K / √F ∧ ∀ r, cost (.reed r) ≤ K / √F) := by
    pulse [h.kit, ht] with k t
    exact P.twin_leaves a k.1 t
  obtain ⟨g,e⟩ := step.choose
  suffices hall : ∀ m, Hazy (z m) (rename (twin _ _ _ g) (z m)) from ⟨g,hall .whole⟩
  apply Node.steps
  · refine le_antisymm (LE.le.trans_eq (ink_le ?_) h.small) (gap_nonneg _ _)
    pulse [e] with p; exact p.1
  · intro r
    refine le_antisymm (LE.le.trans_eq (ink_le ?_) h.small) (gap_nonneg _ _)
    pulse [e] with p; exact p.2 r
  · intro r x y; exact on_rename _ x y (stack_sum h.flat a _ r)

variable (i : ∀ [Tick], Fin P.count)

lemma moderate_loss (h : Flat P b) : Moderate base (glim (P.loss b i)) := by
  have m := (h.monitor i.castSucc).tame
  exact moderate_ink.mp (m.mgap (m.run (pull (P.gate i))))

lemma clutch_gate (h : Ready P b K F) (a : ∀ [Tick], Tone D) :
    let z : ∀ [Tick], (L.slot .low b).Flag ((P.Letter i).prod P.Box) :=
      stack (P.button .low b i) (P.pad a .low b)
    Hazy z (rename (clutch _ _ _ (P.ℓ i)) z) := by
  refine le_antisymm (LE.le.trans_eq (ink_le ?_) h.small) (gap_nonneg _ _)
  pulse [h.kit,h.sensor,h.band,h.sized] with k hs hb hp
  obtain ⟨n,_,hd⟩ := hs
  exact P.clutch_pad a .low k.1 hd hb hp i

variable {V : ∀ [Tick], Alphabet}

theorem test_letter (h : Ready P b K F) (ht : Often (a.Tuned K F b))
    (td : Tame (P.button .low b i))
    (c : ∀ [Tick], V → ZMod (P.ℓ i))
    {y : ∀ [Tick], (L.slot .low b).Flag V} (hy : Tame y) :
    trace y (roll _ _ _ c) (P.pad a .low b) - trace y (digit c) (P.button .low b i) ∈
      Set.Icc 0 (ink (P.loss b i) * gap y 0) := by
  have dt : Detached (P.button .low b i) := by
    unfold button
    refine detached_play _ td ?_
    pulse [h.kit] with k; exact k.2.mean_thermal ..
  constructor
  · refine sub_nonneg.mpr (shift_le dt (h.flat.pad a) hy _ _ _ ?_ (clutch_gate i h _))
    pulse [h.sized] with hp
    exact clutch_shear _ _ _ c (hp.divides i)
  obtain ⟨g,hg⟩ := twin_gate h ht
  let s : ∀ [Tick], Shift V P.Box := roll _ _ _ c
  have e : trace y s (P.pad a .low b) ≤ trace y s (P.pad (.bass _) .low b) := by
    refine shift_le (h.flat.pad a) (h.flat.pad _) hy s s _ ?_ hg
    pulse; exact twin_shear _ _ _ g c
  rw [gap, ← ink_mul (moderate_loss i h.flat) (moderate_ink.mp hy)]
  apply sub_le_iff_le_add'.mpr
  refine e.trans (Sieve.extract P.sieve L.C (temp N) (P.pad (.bass _) .low b) i
    ?_ td (h.flat.monitor i.castSucc) s (digit c) ?_ hy)
  · pulse [h.kit] with k; exact k.2
  · pulse [h.sized] with hp
    exact filter_sends _ _ _ _ hp.inj hp.divides i (hp.simple i) c

private lemma trace_scaled {R : ∀ [Tick], Rack} {A : ∀ [Tick], Alphabet}
    {x : ∀ [Tick], R.Flag A} (tx : Tame x)
    {y : ∀ [Tick], R.Flag V} (ty : Tame y) (s : ∀ [Tick], Shift V A)
    {r : ∀ [Tick], ℝ} (rp : 0 ≤ glim r) (mr : Moderate base (glim r)) :
    trace y s (dilate r x) = ink r * trace y s x := by
  have t : Moderate base (trace y s x) := (tx.run _).mdot (ty.run _)
  rw [trace, trace, ← ink_mul mr (moderate_ink.mp t)]
  apply ink_congr; pulse [rp] with p; exact test_dilate _ _ _ p

/-- Test comparison input for a segment (including arbitrary
external register and rereading of the control on it). -/
theorem extract (h : Ready P b K F) (ht : Often (a.Tuned K F b))
    (td : Tame (P.button .low b i))
    (c : ∀ [Tick], V → ZMod (P.ℓ i))
    {r : ∀ [Tick], ℝ} (rp : 0 ≤ glim r) (mr : Moderate base (glim r)) :
    Compare (digit c) (dilate r (P.button .low b i))
      (roll _ _ _ c) (dilate r (P.pad a .low b)) (ink (r * P.loss b i)) := by
  intro W ctl y hy
  obtain ⟨l,u⟩ := test_letter i h ht td (fun w => c (ctl w)) hy
  rw [trace_scaled (h.flat.pad a).tame hy _ rp mr, trace_scaled td hy _ rp mr, ← mul_sub,
    ink_mul mr (moderate_loss i h.flat), mul_assoc]
  exact ⟨mul_nonneg (ink_nonneg rp) l, mul_le_mul_of_nonneg_left u (ink_nonneg rp)⟩

end Panel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
