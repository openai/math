module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Kite.Lanyard
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-!
# Tracking, packing, and synthesis
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


lemma Inn.mean {A : Alphabet} (h : C.Valid) {x : S.Flag A} (hx : Inn C x) : x.mean = 0 := by
  obtain ⟨_,rfl⟩ := hx
  exact h.mean_embed _

variable {M : Mission} {L : Stage M} {D m : ℕ} {T : ℝ}

namespace Kite
variable {p : (tempo M D m T).Plan}
    {w : (Frame.tiles L D m T).Paint p} {y : YKit M.r}
variable (d : Kite L.F L.C w y (circle p.N))
variable {b' : Band} {q : Nat.Primes}

include d in
private lemma codes (hb : FitsBand T b) (hb' : FitsBand T b') (hq : L.K.good q) :
    ∃ k : Bool → p.Swatches, (∀ l, Short (k l)) ∧
      ∀ (i : L.pane .low b) (j : L.pane .high b') (z x : L.K.Z),
        ((L.pix _ _).shape i).thick z ≠ 0 →
        ((L.pix _ _).shape j).thick x ≠ 0 →
        Joins L.K (shot .low q) z x →
        ∃ l, (w.packet _ _ j).β = k l * (w.packet _ _ i).β := by
  obtain ⟨g,hg,hm⟩ := d.jig.paint.matches' q hq
  let k : Bool → p.Swatches := fun l i ↦ (hg l i).2.unit
  refine ⟨k, fun l ↦ ⟨g l,fun i ↦ (hg l i).1,fun _ ↦ rfl⟩, ?_⟩
  intro i j z x hi hj h
  obtain ⟨_,l,hg⟩ := hm b b' (d.jig.big.fits hb) (d.jig.big.fits hb') i j z x hi hj h
  exact ⟨l, funext fun a ↦ Units.ext (hg a)⟩

lemma high (hb : FitsBand T b) (hb' : FitsBand T b') (hq : L.K.good q)
    (u : p.Swatches) : d.sensor.Tracks q .low b b' u := by
  obtain ⟨k, _, hk⟩ := d.codes hb hb' hq
  refine ⟨fun l ↦ u * (k l)⁻¹, fun _ ↦ trivial, ?_⟩
  intro i j z x hi hj h
  obtain ⟨l,hl⟩ := hk i j z x hi hj h
  refine ⟨l, fun t ↦ congrArg (d.buzz t) ?_⟩
  change u * (w.packet _ _ i).β = (u * (k l)⁻¹) * (w.packet .high b' j).β
  rw [hl, mul_assoc, inv_mul_cancel_left]

variable [Noise.Channels]

lemma low (hs : d.Solo) (hb : FitsBand T b) (hb' : FitsBand T b') (hq : L.K.good q) :
    d.sensor.Tracks q .high b b' d.sensor.root
      (d.sensor.Shears (tempo M D m T).k T .low b') := by
  obtain ⟨k, hk, hm⟩ := d.codes hb' hb hq
  refine ⟨k, fun l ↦ d.shears hs (hk l), ?_⟩
  intro i j z x hi hj h
  obtain ⟨l,hl⟩ := hm j i x z hj hi h
  refine ⟨l, fun t ↦ congrArg (d.buzz t) ?_⟩
  exact (one_mul _).trans hl

lemma good (hs : d.Solo) (hp : ∀ q, M.good q → L.K.good q) :
    d.sensor.Good (tempo M D m T).k T p.n where
  echo _ := d.jig.echo_beacon (fun _ ↦ d.burst_tail ..)
  echoMean _ := d.jig.mean_echo (fun _ ↦ (d.burst_sounds ..).inn.mean d.jig.climate)
  coolMean := d.jig.climate.mean_thermal ..
  warmMean := d.jig.climate.mean_thermal ..
  bands _ _ hb := by
    have h : (tempo M D m T).M^10 ≤ (tempo M D m T).M^500 := by
      tropical [d.jig.big.start]
    let v := d.jig.venue hb
    exact ⟨v.budget fun _ hr ↦ (Ticket.play v hr d.cool_tail h).exact_target v hr (by norm_num),
      v.budget fun _ hr ↦ (Ticket.play v hr d.warm_tail h).exact_target v hr (by norm_num)⟩
  budget _ _ hb _ _ := (d.jig.venue hb).budget fun _ hr ↦
    (d.jig.circuit_ticket hb hr (d.circuit _ _)).exact_target (d.jig.venue hb) hr (by norm_num)
  localCode _ _ _ _ _ _ := ⟨(d.buzz_sounds ..).inn.mean d.jig.climate, d.stable hs _ _⟩
  to_low hb hc q hq _ := d.low hs hb hc (hp q hq)
  to_high hb hc q hq _ := d.high hb hc (hp q hq)
  close _ := Kite.close hs _
  probes := d.probes hs

end Kite

variable [Noise.Channels]

lemma Setup.pack (h : Setup L.F L.C (Frame.tiles L D m T)) (mesh : Mesh (tempo M D m T))
    (hp : ∀ q, M.good q → L.K.good q) :
    L.PackKit (tempo M D m T).k T where
  hide := h.hide mesh
  read n N _ _ hr := by
    let p := h.big.plan hr
    obtain ⟨w,hw⟩ := h.good.paint p
    obtain ⟨y,hy⟩ := mesh
    have hj : Jig L.F L.C w y := ⟨h,hw,hr,hy⟩
    let e : ZMod N ≃ Z N 1 :=
      ⟨fun x _ ↦ x, fun x ↦ x 0, fun _ ↦ rfl,
        fun x ↦ funext fun _ ↦ congrArg x (Subsingleton.elim _ _)⟩
    obtain ⟨d,hd⟩ := Kite.make (V := circle p.N) hj e
    have hs : d.Solo := ⟨rfl, fun x i ↦ by rw [hd]; rfl⟩
    exact ⟨_, d.good hs hp⟩

theorem engine : Engine where
  deep := Setup.deep
  pack _ := Setup.pack


end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
