module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench

/-!
# Passing rates along a shade

Many of the raw payment tests for a pair of plates are not sensitive
to the width of the lamp: in comparing error costs, the destination
cut contains the deep cut, the source need only match under reduction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades

open Filter Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p q : Lamps M} {S : Shades p q} (H : S.Sound s)
include H
variable {P Q R T : Plate p} {P' Q' R' T' : Plate q}

section
variable {X : ∀ i, M.N i} {m : I → Marker}
variable {U V : ∀ i, (p i).Cut (X i)} {u v : ∀ i, (q i).Cut (X i)}

lemma Sound.ble_iff (a : ∀ᶠ i in s.U.f,
    (S i).Reduces (U i) (u i) ∧ (S i).Matches (V i) (v i)) :
    Ble s p m U V ↔ Ble s q m u v := by
  apply tendsto_congr'
  filter_upwards [a,H] with i ai hi
  rw [ai.1.ν_defect hi ai.2]

end

lemma Sound.quote (a : S.Matches s P P') (b : S.Matches s Q Q') (A m) :
    plateQuote s P Q A m =ᶠ[s.U.f] plateQuote s P' Q' A m := by
  filter_upwards [a,b,H] with i ai bi hi
  unfold plateQuote
  rw [((ai _).reduces hi).ν_defect hi (bi _)]

lemma Sound.ordLE_iff (a : S.Matches s P P') (b : S.Matches s Q Q') (x) :
    OrdLE s x P Q ↔ OrdLE s x P' Q' := by
  refine forall_congr' fun A => forall_congr' fun m => forall_congr' fun _ => ?_
  exact tendsto_congr' (H.quote a b A m)

lemma Sound.ordLEUpTo_iff (a : S.Matches s P P') (b : S.Matches s Q Q') (x δ) :
    OrdLEUpTo s x P Q δ ↔ OrdLEUpTo s x P' Q' δ := by
  refine forall_congr' fun A => forall_congr' fun m => forall_congr' fun _ => ?_
  have h := H.quote a b A m
  exact eventually_congr (h.mono fun i hi => Iff.of_eq (congrArg (· ≤ δ) hi))

section
variable [ShadeTools]

lemma Sound.payTest_iff (a : S.Matches s P P') (b : S.Matches s Q Q')
    {Y} {E : Battery M} (f : StepOp Y E) (A B : I → Tokens) (m) :
    Ble s p m (fun i => f.push P i (A i) (B i)) (fun i => Q.wr i (B i) (E i)) ↔
      Ble s q m (fun i => f.push P' i (A i) (B i)) (fun i => Q'.wr i (B i) (E i)) := by
  apply H.ble_iff
  filter_upwards [a,b,H] with i ai bi hi
  exact ⟨(((ai _).wr hi _).reduces hi).push_p hi _, (bi _).wr hi _⟩

lemma Sound.ordPay_iff (a : S.Matches s P P') (b : S.Matches s Q Q')
    (x) {Y} {E : Battery M} (f : StepOp Y E) :
    OrdPay s x P Q f ↔ OrdPay s x P' Q' f :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    H.payTest_iff a b f _ _ _

lemma Sound.ordPull_iff (a : S.Matches s P P') (b : S.Matches s Q Q')
    (x) {Y} {E : Battery M} (f : StepOp Y E) :
    OrdPull s x P Q f ↔ OrdPull s x P' Q' f := by
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => H.ble_iff ?_
  filter_upwards [a,b,H] with i ai bi hi
  exact ⟨(((bi _).wr hi _).pull_p hi _).reduces hi, (ai _).wr hi _⟩

lemma Sound.ordBlend (a : S.Matches s P P') (b : S.Matches s Q Q')
    (c : S.Matches s R R') {x y} (hf : OrdFree s x P)
    (h : OrdBlend s x y P' Q' R') :
    OrdBlend s x y P Q R := by
  intro A B m k hm hk hfits
  refine (H.ble_iff ?_).mpr (h A B m k hm hk hfits)
  filter_upwards [a,b,c,H,hf A m hm] with i ai bi ci hi hfi
  have hrect := ((ai _).reduces hi).rectangle hi ((bi (B i)).reduces hi) hfi
  exact ⟨hrect.push_p hi _,ci _⟩

end

omit H

variable {D ι : Type} {d : Duplex p D} {e : Duplex q D}

lemma Agrees.quote_iff (h : S.Agrees s d e) (x a r) :
    d.Quote s x a r ↔ e.Quote s x a r :=
  forall_congr' fun A => forall_congr' fun m => forall_congr' fun _ =>
    tendsto_congr' (h.sound.quote (h.cuts ..) (h.cuts ..) A m)

lemma Agrees.bounded (h : S.Agrees s d e) {x a} (hb : e.Bounded s x a) :
    d.Bounded s x a := by
  intro A m hm
  obtain ⟨r,hr⟩ := hb A m hm
  refine ⟨r, ?_⟩
  filter_upwards [hr, h.sound.quote (h.cuts a false) (h.cuts a true) A m] with i hi hq
  exact hq.le.trans hi

variable [AddCommGroup D] {k : Heading D ι}

lemma Agrees.raises_iff (h : S.Agrees s d e) (y b) :
    d.Raises y b ↔ e.Raises y b := by rw [Duplex.Raises, Duplex.Raises, h.zone]

lemma Agrees.pays [ShadeTools] (h : S.Agrees s d e)
    (hf : ∀ x a, d.zone x a → ∀ c, OrdFree s x (d.cut a c))
    (a : S.Matches s P P') {y b c} (hp : e.Pays s y b P' c) :
    d.Pays s y b P c where
  raises := (h.raises_iff ..).mpr hp.raises
  free := hf _ _
  blend hz c := h.sound.ordBlend (h.cuts ..) a (h.cuts ..) (hf _ _ hz c)
    (hp.blend (by rwa [← h.zone]) c)

lemma Agrees.sales [ShadeTools] (h : S.Agrees s d e)
    (hf : ∀ x a, d.zone x a → ∀ c, OrdFree s x (d.cut a c))
    (hs : e.Sales s k) : d.Sales s k :=
  fun y b live c => h.pays hf (h.cuts ..) (hs y b live c)

lemma Agrees.rates (h : S.Agrees s d e) (hr : e.Rates s k) :
    d.Rates s k where
  white := by rw [h.zone]; exact hr.white
  zone := by rw [h.zone]; exact hr.zone
  low hz := by
    rw [h.zone] at hz
    exact (h.sound.ordLE_iff (h.cuts ..) (h.cuts ..) _).mpr (hr.low hz)
  anti hz hz' hb c := by
    rw [h.zone] at hz hz'
    exact (h.sound.ordLE_iff (h.cuts ..) (h.cuts ..) _).mpr (hr.anti hz hz' hb c)
  kill {x a} live A m hm := by
    refine (h.sound.ble_iff ?_).mpr (hr.kill live A m hm)
    filter_upwards [h.sound,h.cuts a true] with i hi low
    exact ⟨hi.reduces_τ ..,low _⟩
  bounded live := h.bounded (hr.bounded live)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades
