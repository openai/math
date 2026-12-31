module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Acorn
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
Acorn rays; slack and corner positivity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Payee
open Flight

variable {g : Payee x U m Y}
namespace Acorn
variable (j : g.Acorn)
abbrev lab := g.head.label j.y.width j.d
abbrev rider : Rider x U m Y := ⟨g.t, j.y⟩

theorem ready (s : Staffed x U m Y) : j.rider.Ready :=
  ⟨s, s.canon, g.resetParcel j.test, j.rank⟩

theorem supports : Y.supports j.y.width := j.test.approaches.supports

abbrev width (a : g.Seed) := j.rider.width (g.grain a)
abbrev fee (a : g.Seed) := a.2 + j.d
abbrev Pos (a : g.Seed) := g.head.pos (j.width a) (j.fee a)

lemma mass_eq (a : g.Seed) : g.mass a j.packet = PIT.rank g.M U (g.grain a).box :=
  (congrArg (_*·) j.rank_packet).trans (mul_one _)
lemma width_eq (a : g.Seed) : g.width a j.packet = j.width a := g.width_eq a j.packet
lemma fee_eq (a : g.Seed) : g.fee a j.packet = j.fee a := g.fee_eq a j.packet

lemma live_pos (valid : g.head.Valid Y) {a : g.Seed} (p : j.Pos a) : g.live a j.packet := by
  unfold Payee.live
  rw [width_eq, fee_eq]
  exact valid.live_of_pos (a.1.property.width.supports.add j.supports) p

lemma pos_iff (valid : g.head.Valid Y) (a : g.Seed) :
    j.Pos a ↔ g.head.cone.Pos (Lab.qr (g.head.label (g.grain a).width a.2 + j.lab)) := by
  unfold Pos Heading.pos
  change g.head.cone.Pos (Lab.qr (g.head.label (_ + _) (_ + _))) ↔ _
  rw [valid.label_add]
end Acorn

abbrev Step := Unit → ℚ

omit [Serre.Available] in
theorem slack {ι : Type} (L : Lab ι) {a d : ι → ℚ}
    (ha : L.Pos (Lab.qr a)) (hd : L.Pos (Lab.qr d)) :
    ∃ b : Step, Sky.Left b ∧ ∀ t : Step, b ≤ t → L.Pos (Lab.qr (a + t ()•d)) := by
  let w : ℚ → ι → ℝ := fun t => Lab.qr a + (t : ℝ)•Lab.qr d
  have k : Continuous w := by unfold w; fun_prop
  have h : L.Pos (w 0) := by simpa [w]
  have z : ∀ᶠt in 𝓝[<] (0 : ℚ), L.Pos (w t) := (k.continuousWithinAt (L.isOpen.mem_nhds h))
  have l : ∀ᶠt in 𝓝[<] (0 : ℚ), t < 0 := self_mem_nhdsWithin
  obtain ⟨b, h, hb⟩ := (z.and l).exists
  refine ⟨fun _ => b, fun _ => hb, fun t ht => ?_⟩
  rw [map_add, map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
  suffices ∀ s : ℚ, b ≤ s → L.Pos (w s) from this _ (ht ())
  intro s hs
  rcases hs.eq_or_lt with e|e
  · exact e ▸ h
  have : (b : ℝ) < s := by exact_mod_cast e
  simpa [w, add_assoc, ← add_smul] using L.add h (L.smul (sub_pos.mpr this) hd)

def Groove (j : Step → g.Acorn) : Prop :=
  ∃ d, g.head.cone.Pos (Lab.qr d) ∧ ∀ t, (j t).lab = (j 0).lab + t ()•d

namespace Groove
variable {j : Step → g.Acorn} (r : Groove j) (valid : g.head.Valid Y)
include r valid

lemma opens {a : g.Seed} (p : (j 0).Pos a) :
    ∃ b : Step, Sky.Left b ∧ ∀ t, b ≤ t → (j t).Pos a := by
  obtain ⟨d, hd, h⟩ := r
  obtain ⟨b, hb, z⟩ := slack _ (((j 0).pos_iff valid _).mp p) hd
  refine ⟨b, hb, fun t ht => ?_⟩
  rw [Acorn.pos_iff _ valid, h, ← add_assoc]
  exact z _ ht

lemma later {a : g.Seed} (p : (j 0).Pos a) {t} (ht : 0 ≤ t) : (j t).Pos a := by
  obtain ⟨_, hb, z⟩ := r.opens valid p
  exact z t fun i => (hb i).le.trans (ht i)

end Groove
end Payee
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
