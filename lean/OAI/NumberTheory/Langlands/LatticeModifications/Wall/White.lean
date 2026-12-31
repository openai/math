module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Box

/-! # A marking in the standard position -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open CategoryTheory _root_.OAI.NumberTheory.Langlands.Witt AG

variable {R : Roster} {S : Shape R} {A B : R.Alg}

namespace Ground

variable {G : Ground} {A : G.Alg} [Nontrivial A] [PerfectRing A G.p]

lemma ratConst_integral (j : G.J) :
    G.ratConst A j ∈ Gauge.laurent.range ↔ j ∈ J.unit .. := by
  let f := algebraMap G.k A
  change Gauge.map (Laurent.map f) (J.gauge j) ∈ _ ↔ _
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := Gauge.bounded_zero_iff.mpr h
    have hi := RingHom.injective f
    rw [← map_inv] at h₂
    exact J.mem_unit.mpr ⟨fun e i k => (Laurent.fil_map_iff hi).mp (h₁ e i k),
      fun e i k => (Laurent.fil_map_iff hi).mp (h₂ e i k)⟩
  · rintro ⟨g,hg⟩
    exact ⟨Gauge.map (WittVector.map f) g,
      (Gauge.laurent_map ..).trans (congrArg _ hg)⟩

end Ground

namespace Badge

def White (b : Badge S A) : Prop :=
  ∀ i, b.g i ∈ Gauge.laurent.range

variable {b : Badge S A}


lemma White.map (hw : b.White) (f : A ⟶ B) : (b.map f).White := by
  intro i
  obtain ⟨g,hg⟩ := hw i
  exact ⟨Gauge.map (WittVector.map f.hom.toRingHom) g,
    (Gauge.laurent_map ..).trans (congrArg _ hg)⟩

open Shape

lemma act_white (a h) : (b.act a h).White ↔ b.White :=
  forall_congr' fun i =>
    Gauge.laurent.range.mul_mem_cancel_right (y := b.g i) (x := (Actor.close i a)⁻¹)
      (Gauge.laurent.range.inv_mem ⟨Gauge.map (R.unjet A) (a i).2, rfl⟩)

lemma White.shift_iff [Nontrivial A] [PerfectRing A R.p]
    (hw : b.White) (j : R.JAll) :
    (j • b).White ↔ j ∈ R.JBox := by
  rw [R.mem_JBox]
  apply forall_congr'
  intro i
  rw [smul_g,Gauge.laurent.range.mul_mem_cancel_right (hw i),Ground.ratConst_integral]

end Badge
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
