module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.Clarity
public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank

import OAI.NumberTheory.Langlands.LatticeModifications.Exchange
import OAI.NumberTheory.Langlands.LatticeModifications.Drum.Chorus.Stanza.Soloist
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation

/-!
# Opal pricing
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Drum Crystal _root_.Topology

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} [GenericKit.{0}] [VelocityKit.{0}]
  [BT.AptAPI.{0}] [Pin.Supply] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

theorem Fleet.Rigorous.opal [Serre.Available.{u}] (hf : f.Rigorous)
    (cl : f.Clarity l) (ahead : ∀ q : l.Quake, q.Ahead) (rad : f.IsRadial S) :
    Fleet.Opal.{u} f l := by
  intro I U _ y r C _ _ _ _ _ _ _ D hd q P A d hr hv v Z B good hk c hc sold
  have : ∀ i, Subsingleton (Eval (C i)) := fun i => hf.eval_unique (hd i)
  have mem := Badges.mem_atSlot.mp hv.fast.1
  have H : Chorus U f D r A B d v.width :=
    ⟨cl,ahead,hd,good,hv,hk,hr.flight.big _ mem.1,
      hr.toll (Finset.mem_image.mpr ⟨_, mem⟩),v.width_pos⟩
  have loc (n : d.Note A) (t) {zone : Set (S.Pegboard Z → ℝ)} {fee : (S.Pegboard Z → ℝ) → ℝ}
      (sub : zone ⊆ B.cone) (nn : ∀ z ∈ zone, 0 ≤ fee z)

      (pay : d.Hums U r D A B H.k v.width n zone fee) :
      LocalPay zone (c t) (c (n::t)) fee := by
    intro τ _ s z hz h a b
    obtain ⟨radius,pos,test⟩ := exchange (q := q) (P := P) (v := v)
      pay (fun i => hf.doublet (hd i)) H.large t s z hz (fun j => nn _ (hz j)) h
    exact test.compare
      (fun _ _ => consignment_ok n t s _ _ _)
      (hr := fun j => hc _ _) (hr' := fun j => hc _ _)
      (a := fun j => c t (s j) (z j) (h j - fee (z j))) (b := fun j => c (n::t) (s j) (z j) (h j))
      (fun j => sold _ _ _ (sub (hz j)) _ pos _)
      (fun j => sold _ _ _ (sub (hz j)) _ pos _)
      a b
  refine ⟨fun n t => loc n t .rfl (fun _ _ => le_rfl)
    (H.hums_zero (fun i => hf.rankLaw (hd i)) n), ?_⟩
  intro n a read z g zone b hb
  let w : H.Stanza := ⟨a,n,read,z,g,zone.1,zone.2,b,hb⟩
  obtain ⟨cap,pos,pay⟩ := w.play rad
  refine ⟨cap,pos, fun ℓ hℓ t => loc n t w.region_sub ?_ (pay ℓ hℓ)⟩
  intro z hz
  refine mul_nonneg hℓ.1 (add_nonneg ?_ (B.goodCone.pos (w.region_sub hz) _).le)
  refine ge_of_tendsto (hb a) (.of_forall fun i => div_nonneg ?_ (v.width_pos i).le)
  rcases (good H.k).setBack with ⟨_,he⟩ | clear

  · change 0 ≤ (B.atSlot H.k).base a
    rw [he]; exact le_rfl
  · exact (r.v0.quake _).tariff_nonneg.trans (clear.pos a).le

end OAI.NumberTheory.Langlands.LatticeModifications
