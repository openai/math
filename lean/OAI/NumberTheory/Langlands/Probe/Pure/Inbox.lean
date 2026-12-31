module

public import OAI.NumberTheory.Langlands.Probe.KernelSeed
public import OAI.NumberTheory.Langlands.Probe.Pure.Calendar
public import OAI.NumberTheory.Langlands.Probe.ForecastAPI
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Continuation
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Both readings at the roots

With the same pullback U ("up") from d-axis probes to d-root probes
and the same price family at the roots, obtain *both*
* the Euler finite price: display via U, read at staggered root positions;
* the pure (§63) finite price: display via U, read at equal root positions.

For the latter we must establish price descent from the roots.
Compared with the staggered argument (KernelSeed), we have new boundary
estimates via the cofree box method.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pure
open _root_.CategoryTheory Limits DG Filter Topology
open Root

variable {d : ℕ}

def flat (d : ℕ) (z : Unit → ℂ) : Fin d → ℂ := (fun _ => z ()) + 1

variable {z : Unit → ℂ}

lemma flat_upper (hz : z ∈ upper) : flat d z ∈ upper :=
  fun _ => by simpa [flat] using hz ()

lemma flat_trace (z) (w) : traceAt (flat d z) 0 w = flat d (traceAt z 0 w) := by
  ext i : 1
  simp [flat,traceAt,spot]
  ring

lemma flat_left (z : Unit → ℂ) (x : Unit → ℤ) :
    left (dims d) (fun _ => z ()) (realInt (diagonal d (x ()))) =
    left (one d) z (realInt x) := by
  simp [left,realInt,diagonal,dims,one,mul_sub]

lemma mult_factorial (d : ℕ) : mult d = d.factorial := by
  have h (n : ℕ) : (∏ i : Fin n, (i.val + 1)) = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc,Nat.factorial_succ]
      simp [ih,mul_comm]
  unfold mult Tuft
  rw [Monom.card (fun i => by simp [diagonal,stair])]
  simp [diagonal,stair,dims,h]

section

variable [SeedAPI] [OrchidAPI.{0}] {T : DGCat.{0}} [Stable T]
    {P : Price T.triCat} {V : (Fin d → ℂ) → Price (rootCat d T)} {r : TollRate}
    (U : Pusher d T) (h : Outlook P V r) (hz : z ∈ upper)

include h hz

private lemma flat_pay {X : fieldCat d T} {A} {x : Unit → ℤ}
    {η : A ⟶ cell X x} (o : Orchid η) :
    Pay P A (V (flat d z)) (U.up.obj X) (left (one d) z (realInt x))
      ((-(x () : ℂ) - z ()) ^ d) := by
  have s := units_day h (z := fun _ => z ()) (fun _ => hz ()) (U.orchid (x ()) o)
  rw [flat_left z x] at s
  simpa [flat,gold,units,diagonal] using s

private lemma flat_box {p} {X : fieldCat d T} (f)
    (l : ∀ y ∈ box (one d) (sub (one d) f), P.Low p (cell X y)) :
    (V (flat d z)).Low (p + right (one d) z (realInt (f+1))) (U.up.obj X) :=
  box_low hz U.exact (fun _ _ _ _ o _ => (flat_pay U h hz o).low) f l

private lemma flat_mill (f) (c) (l : adjacent (one d) z f ≤ c) :
    (V (flat d z)).SendsLow (V (flat d z)) U.mill c := by
  intro p Y b
  refine (V _).low_mono (flat_box U h hz (X := (harvest d T).obj Y)
    (p := p + left (one d) z (realInt f)) f ?_) (by
      unfold adjacent at l; linarith)
  intro y hy
  rw [after]
  have a := (units_day h (z := fun _ => z ()) (fun _ => hz ())).cell_low (diagonal d (y ())) b
  rw [flat_left z y] at a
  exact P.low_mono a (by gcongr; exact left_mono hz (sub_top hy))

variable [RectangleAPI.{0}] [Price.RelationAPI] [PusherAPI]

private lemma flat_strict : (V (flat d z)).SendsLow (V (flat d z)) U.mill 0 := by
  obtain ⟨G,e⟩ := PusherAPI.enh U
  have t := h.holo_trace (flat_upper hz)
  let W w := V (traceAt (flat d z) 0 w)
  have g := Price.RelationAPI.low W W G
  rw [e] at g
  rw [← traceAt_zero (flat d z)]
  refine propagate_adjacent (one d) hz g t t
    (fun _ hw => ⟨h.complete _,h.complete _,?_⟩) ?_
  · exact Price.MapBounded.propagate upper_preconnected h.continuousOn h.continuousOn
      (wave_upper hz) (U.mill_bounded h hz) (traceAt_upper (flat_upper hz) _ hw)
  · intro w hw x b l
    rw [zero_add] at l
    unfold W
    rw [flat_trace]
    exact flat_mill U h (traceAt_upper hz _ hw) x _ l.le

private lemma flat_viable : Viable U (V (flat d z)) P.toCuts (d+1) where
  upper {p X} a y := h.eval_ge (flat_upper hz) y ((V _).high_ge a) (by
    exact sub_lt_sub_left ((right_le _ (flat_upper hz) _).trans_lt (by rw [dim_wave]; linarith)) _)
  lower a y := P.low_mono (h.eval_low (flat_upper hz) y a)
    (add_le_add le_rfl ((left_le _ (flat_upper hz) _).trans (by rw [dim_wave]; linarith)))
  stable a := by simpa using flat_strict U h hz a
  saves {p X} a := by
    refine (V _).low_mono (flat_box U h hz (p := p) (pt d) ?_)
      (add_le_add le_rfl ((right_le _ hz _).trans (by rw [dim_field]; linarith)))
    rw [show sub (one d) (pt d) = 0 by ext; simp [sub,pt,one]]
    exact fun y hy => a (y ()) (box_zero.mp hy ()).1 (box_zero.mp hy ()).2

end

abbrev Tick (C : TriCat.{0}) := {p : Price C // p.Complete}

def rateUp (d : ℕ) := (mult d : ℝ)⁻¹

lemma rateUp_pos (d) : 0 < rateUp d := inv_pos.mpr (mult_real d)

lemma pull_continuousOn {C E : TriCat.{0}}
    {S : Type*} [TopologicalSpace S] {s : Set S} {P : S → Price C} {Q : S → Price E}
    {F : C ⥤ E} {k : ℝ} (pos : 0 < k)
    (h : ∀ a ∈ s, (P a).Display ((Q a).scale k 0) F)
    (t : ContinuousOn Q s) : ContinuousOn P s := by
  intro a ha
  rw [ContinuousWithinAt,Price.tendsto_iff]
  intro δ hp
  filter_upwards [Price.tendsto_iff.mp (t a ha) _ hp,self_mem_nhdsWithin]
    with b c hb
  exact (h a ha).close (h b hb) (c.scale pos _)

variable [Price.RelationAPI] [ForecastAPI] [SeedAPI] [PusherAPI]
    [OrchidAPI.{0}] [RectangleAPI.{0}] [Price.DiagPeakAPI]
    {T : DGCat.{0}} [Stable T] (U : Pusher d T) (P : Tick T.triCat)

lemma root_euler (hz : z ∈ upper) :
    (meshPrice (one d) P z).Display
      ((meshPrice (dims d) P (wave d z)).scale (rateUp d) 0) U.up := by
  have h := meshForecast (dims d) P
  have w (x) : ∃ Q, Q.Complete ∧ (x ∈ upper → Scanned U (meshPrice (dims d) P) x Q) := by
    by_cases hx : x ∈ upper
    · obtain ⟨Q,q,c⟩ := scan_at h P.property U hx
      exact ⟨Q,c,fun _ => q⟩
    · obtain ⟨Q,q,c⟩ := scan_at h P.property U hz
      exact ⟨Q,c,fun e => (hx e).elim⟩
  choose W cw scan using w
  have cont : ContinuousOn (fun z => meshPrice (dims d) P (wave d z)) upper :=
    h.continuousOn.comp (by unfold wave; fun_prop) (fun _ => wave_upper)
  have f : Forecast (one d) (tests ℤ (one d) T) P.val W _ := {
    exact _ := eval_exact ..
    complete := cw
    continuousOn := pull_continuousOn (rateUp_pos d) scan cont
    charge := scan_stamp scan h
    issue hx := (scan _ hx).issue h hx
    redeem hx := (scan _ hx).redeem h hx
    meter hx := (scan _ hx).meter h hx
  }
  rw [← f.survey.eq (meshForecast _ P) hz]
  exact scan z hz

lemma root_pure (hz : z ∈ upper) :
    ∃ Q : Tick (fieldCat d T), Day (one d) P.val z Q.val ∧
      Q.val.Display ((meshPrice (dims d) P (flat d z)).scale (rateUp d) 0) U.up := by
  have h := meshForecast (dims d) P
  obtain ⟨Q,q⟩ := PusherAPI.desc (flat_viable U h hz)
  have q' := q.scale (rateUp_pos d) 0
  obtain ⟨_,close⟩ := Price.exists_close upper_preconnected h.continuousOn
    (wave_upper hz) (flat_upper hz)
  have c := (root_euler U P hz).close q' (close.scale (rateUp_pos d) 0)
  refine ⟨⟨_,((meshForecast _ P).complete _).of_close c⟩,?_,q'⟩
  change Day (one d) P.val z (Q.scale (rateUp d) 0)
  intro x A X i o
  have s := flat_pay U h hz o
  constructor
  · intro p a
    rw [Q.scale_low,sub_zero]
    exact q.low_iff.mp (s.low a)
  · intro p a
    rw [Q.scale_high,sub_zero]
    exact q.high_iff.mp (s.high a)
  · rw [Q.scale_Z (rateUp_pos d),← q.charge,s.Z]
    simp [rateUp,mult_factorial,gold,one]
    ring

end OAI.NumberTheory.Langlands.Probe.Pure
