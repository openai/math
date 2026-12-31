module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Root
import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Curtain
import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Swoop
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight

/-!
# A score for an entire itinerary

We have synchronization lemmas for pairs of cues (the two sides of a
recut). Here we synchronize on an arbitrary finite set of demands.
After passing to a root (cost a power of p), **one cue per quake**.
Common cue across each exchange and twirl match for each rotation.
Handles simultaneous earlier precision prescriptions.

Trick: synchronize at the pins themselves. Use a graph with the
actual tags as vertices and Frobenius arrows. At one step pay a
p-th root to pull a target prescription backward through an arrow.
Recursively drop all sinks; at stabilization only the p tag can remain, where one
zero polynomial suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Opera

open Wall FieldSetup Scope.Quake
open Polynomial

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p}
variable {s : Sunset l}

private lemma zoom_mul (e d : ℕ+) (x) : zoom (e * d) x = zoom e (zoom d x) := by
  cases x with
  | top => simp
  | coe y => simp [mul_assoc]

private lemma spinN (P : Pin l) : P.spin.N = zoom (pinPrime p) P.N := rfl

/-- Combining two prescriptions at a vertex is cheap: just take the
one of higher precision. -/
private lemma duet {z : StringTag p} {P Q : Pin l}
    (f : P.Fits s z) (g : Q.Fits s z) :
    ∃ R : Pin l, R.Fits s z ∧ P.N ≤ R.N ∧ Q.N ≤ R.N := by
  rcases le_total P.N Q.N with h | h
  · exact ⟨Q, g, h, le_rfl⟩
  · exact ⟨P, f, le_rfl, h⟩

-- Terminal case. Every fit is at tag p itself:
-- otherwise take the smallest nonzero norm and push forward once.
private lemma still (A : Finset (StringTag p)) (P : StringTag p → Pin l)
    (f : ∀ z ∈ A, (P z).Fits s z)
    (stays : ∀ z ∈ A, Tag.F 1 z ∈ A) :
    ∃ H : Pin l, H.N = ⊤ ∧ H.spin = H ∧ ∀ z ∈ A, H.Fits s z := by
  classical
  choose! a ha using fun z hz => Pin.fits_pale.mp (f z hz).pale
  have zero (z) (hz : z ∈ A) : a z = 0 := by
    by_contra ne
    let B := A.filter (fun v => 0 < ‖a v‖)
    obtain ⟨x, xB, m⟩ := B.exists_min_image (fun v => ‖a v‖)
      ⟨z, Finset.mem_filter.mpr ⟨hz, norm_pos_iff.mpr ne⟩⟩
    obtain ⟨hx, pos⟩ := Finset.mem_filter.mp xB
    have hy := stays x hx
    have eq := (ha _ hy).1
    rw [Tag.F_α, zpow_one, (ha x hx).1, map_sub, map_natCast, Witt.frob_teichmuller] at eq
    have ae : a (Tag.F 1 x) = a x ^ p.val := by
      apply neg_injective
      rw [← l.field.coeff0_adjust, ← l.field.coeff0_adjust]
      exact congrArg (fun w => w.coeff 0) eq.symm
    have small := (ha x hx).2.trans_lt s.small
    have le := m _ (Finset.mem_filter.mpr ⟨hy, by rw [ae, norm_pow]; exact pow_pos pos _⟩)
    rw [ae, norm_pow] at le
    exact (pow_right_strictAnti₀ pos small p.property.one_lt).not_ge (by simpa using le)
  refine ⟨⟨0, by rw [eval_zero], ⊤⟩, rfl, ?_, ?_⟩
  · simp [Pin.spin, zero_pow p.property.ne_zero]
  · intro z hz
    exact Pin.fits_iff.mpr ⟨a z, (ha z hz).1, by rw [zero z hz]; simp⟩

private lemma score_pins (A : Finset (StringTag p)) (P : StringTag p → Pin l)
    (fit : ∀ z ∈ A, (P z).Fits s z) :
    ∃ d ≤ A.card, ∃ t : Sunset l, t.floor = s.floor ∧ Root s t (pinPrime p ^ d) ∧
      ∃ Q : StringTag p → Pin l, (∀ z ∈ A, (Q z).Fits t z) ∧
        (∀ z ∈ A, zoom (pinPrime p ^ d) (P z).N ≤ (Q z).N) ∧
        (∀ z ∈ A, Tag.F 1 z ∈ A → Q (Tag.F 1 z) = (Q z).spin) := by
  classical
  let f : StringTag p → StringTag p := Tag.F 1
  induction A using Finset.strongInductionOn generalizing s P with
  | _ A ih =>
    by_cases cyc : ∀ z ∈ A, f z ∈ A
    · obtain ⟨H, maximal, spin, fits⟩ := still A P fit cyc
      refine ⟨0, Nat.zero_le _, s, rfl, by simpa using Root.refl s, fun _ => H,
        fits, fun z _ => maximal.symm ▸ le_top, fun _ _ _ => spin.symm⟩
    let B := A.filter (fun z => f z ∈ A)
    have ba : B ⊂ A := ⟨Finset.filter_subset _ _, fun sub =>
      cyc (fun _ hz => (Finset.mem_filter.mp (sub hz)).2)⟩
    -- Pull the arrows back one step, combining with prescriptions at their sources too.
    obtain ⟨t, te, st⟩ := root_exists s (pinPrime p) s.floor le_rfl
    let P' z := (P z).root (pinPrime p)
    have fit' (z) (hz : z ∈ A) : (P' z).Fits t z := (Pin.fits_root st _ _).mpr (fit z hz)
    have h (z) (hz : z ∈ B) :
        ∃ R : Pin l, R.Fits t z ∧ (P' z).N ≤ R.N ∧ (P' (f z)).N ≤ R.spin.N := by
      obtain ⟨L, e⟩ := (P (f z)).has_preimage
      obtain ⟨za, fa⟩ := Finset.mem_filter.mp hz
      have fL : L.Fits t z := Pin.of_spin (by rw [e]; exact fit' _ fa)
      obtain ⟨R, fR, r1, r2⟩ := duet (fit' z za) fL
      exact ⟨R, fR, r1, (congrArg Pin.N e.symm).trans_le
        (by rw [spinN, spinN]; exact zoom_mono _ r2)⟩
    have : Nonempty (Pin l) := ⟨Pin.pale l⟩
    choose! R fR r1 r2 using h
    obtain ⟨d, hd, u, ue, tu, Q, fQ, mQ, g⟩ := ih B ba R fR
    refine ⟨d + 1, lt_of_le_of_lt hd (Finset.card_lt_card ba), u, ue.trans te,
      ?_, ?_⟩
    · rw [pow_succ]
      exact st.trans tu
    rw [pow_succ]
    have inj : Function.Injective f :=
      Function.LeftInverse.injective (g := Tag.F (-1)) (fun x => by
        simp [f, ← Tag.F_add])
    -- Fill sinks. New pins match all arrows by injectivity.
    let e := pinPrime p ^ d
    have fill (z) (hz : z ∈ A) :
        ∃ L : Pin l, L.Fits u z ∧ zoom e (P' z).N ≤ L.N ∧
          (z ∈ B → L = Q z) ∧ (∀ x ∈ B, z = f x → L = (Q x).spin) := by
      by_cases b : z ∈ B
      · exact ⟨_, fQ z b, (zoom_mono _ (r1 z b)).trans (mQ z b), fun _ => rfl,
          by rintro x bx rfl; exact g x bx b⟩
      by_cases hit : ∃ x ∈ B, z = f x
      · obtain ⟨x, bx, rfl⟩ := hit
        refine ⟨_, (fQ x bx).spin, (zoom_mono _ (r2 x bx)).trans ?_, fun hb => (b hb).elim,
          fun y _ hy => by rw [inj hy]⟩
        rw [spinN, ← zoom_mul, mul_comm, zoom_mul, spinN]
        exact zoom_mono _ (mQ x bx)
      · exact ⟨_, (Pin.fits_root tu _ _).mpr (fit' z hz), le_rfl,
          fun hb => (b hb).elim, fun x bx h => (hit ⟨x, bx, h⟩).elim⟩
    choose! N fN mN same spin using fill
    refine ⟨N, fN, fun z hz => ?_, fun z hz hf => ?_⟩
    · rw [zoom_mul]; exact mN z hz
    · have b : z ∈ B := Finset.mem_filter.mpr ⟨hz, hf⟩
      rw [same z hz b]
      exact spin _ hf z b rfl

namespace Cue

/-- Synchronized cues through **any** finite set of earlier requests at
one sunset. They depend only on the tags. In particular the same
cue is used across a joint quake and its banks. -/
theorem score {I : Type} [Finite I] (q : I → l.Quake) (u : I → Cue l)
    (ok : ∀ i, u i ∈ Window s (q i)) :
    ∃ (d : ℕ) (t : Sunset l) (v : I → Cue l),
      t.floor = s.floor ∧ Root s t (pinPrime p ^ d) ∧
      (∀ i, v i ∈ Window t (q i)) ∧
      (∀ i, (u i).Zoom (v i) (pinPrime p ^ d)) ∧
      (∀ i j, (q i).tag = (q j).tag → v i = v j) ∧
      (∀ i j z, Rotate z (q i) false (q j) false → v j = (v i).twirl z) := by
  classical
  let := Fintype.ofFinite I
  let a : I × S.clock.Panel → StringTag p := fun x => (q x.1).tag x.2
  let P : I × S.clock.Panel → Pin l := fun x => (u x.1).pin x.2
  let A := Finset.univ.image a
  have mem (i k) : (q i).tag k ∈ A :=
    Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩
  have top (z) (hz : z ∈ A) :
      ∃ R : Pin l, R.Fits s z ∧ ∀ x, a x = z → (P x).N ≤ R.N := by
    let B := Finset.univ.filter (fun x => a x = z)
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, m⟩ :=
      B.exists_max_image (fun i => (P i).N) ⟨x, Finset.mem_filter.mpr ⟨hx, e⟩⟩
    rw [← (Finset.mem_filter.mp hy).2]
    refine ⟨P y, (window_iff.mp (ok _)).2 _, fun w h => m _ ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hy).2⟩
  have : Nonempty (Pin l) := ⟨Pin.pale l⟩
  choose! R fR mR using top
  obtain ⟨d, -, t, e, h, Q, fQ, mQ, spin⟩ := score_pins A R fR
  let v (i) : Cue l := ⟨t, fun k => Q ((q i).tag k)⟩
  refine ⟨d, t, v, e, h, fun i => window_iff.mpr ⟨rfl, fun k => fQ _ (mem i k)⟩, ?_, ?_, ?_⟩
  · exact fun i => ⟨by rw [(ok i).1]; exact h, fun k =>
      (zoom_mono _ (mR _ (mem i k) (i, k) rfl)).trans (mQ _ (mem i k))⟩
  · intro i j eq
    unfold v
    rw [eq]
  · intro i j z r
    unfold twirl
    dsimp [v]
    congr 1
    funext k
    split
    · subst k
      rw [r.tag_i]
      exact spin _ (mem i _) (by rw [← r.tag_i]; exact mem j _)
    · rename_i ne
      rw [r.tag_same _ ne]

lemma Zoom.splits {q : l.Quake} {u v : Cue l} {n} {b : q.shape.Pivot}
    (h : u.Zoom v n) (d : q.Divided) (r : u.Splits q b) (f : v.Fits q) :
    v.Splits q b := by
  have top i (x : (u.pin i).N = ⊤) : (v.pin i).N = ⊤ :=
    top_unique (by simpa [x] using h.le i)
  exact split_of_exact f d (top _ r.x) (top _ r.y)

end Cue

end OAI.NumberTheory.Langlands.LatticeModifications.Opera
