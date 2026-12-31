module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clarity
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxCourt
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.DrumRank
import OAI.NumberTheory.Langlands.LatticeModifications.Strict

/-!
# Clarity in court
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Clarity

open CategoryTheory.Langlands
open Filter FieldSetup

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {K : LabelKit} {R : RateAtlas K}
  {D : ∀ i, Vox R p (C i)}
  {f : Fleet R p} {r : Station I l y} {d : Drum S I} {A : Badges}
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  (hf : f.Clarity l) (hD : ∀ i, f.has (D i)) (hr : r.Valid U A)

include hf hD hr

lemma joint (n : ℕ) (b : A) :
    ∀ᶠ i in U.f, ∀ x, r.Court A n i x →
      ∀ j, (D i).ClearSong (r.x b) (r.joints A i x b j) := by
  obtain ⟨B,hB⟩ := (hr.s.color b b.2).norm.isBoundedUnder_le
  have hm : Tendsto (fun i => r.micro i b) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (hr.flight.big b b.2)
  filter_upwards [hr.keeps_strict,hB,hm.eventually (hf (r.x b) n B)] with i hs hi hc x hx
  exact hc (hD i) (x.site (r.s i) b _) (hx.bound _ _) (hx.level b b.2)
    (subset_closure (hs b b.2)) hi

lemma note (hv : d.Valid r U A) (n : ℕ) (k : d.Note A) :
    ∀ᶠ i in U.f, ∀ x, r.Court A n i x →
      (D i).ClearSong (d.chip r) (d.note r i x k) := by
  obtain ⟨z,hz⟩ := hv.compact
  have hm : Tendsto (d.micro r) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (hr.flight.big _ (Badges.mem_atSlot.mp hv.fast.1).1)
  filter_upwards [hz,hm.eventually (hf (d.chip r) (max n z) ‖d.color k‖)] with i hz hc x hx
  exact hc (hD i) (d.site r i (x.pair ⟨_,k.2⟩) k)
    ((hx.mono (le_max_left ..)).bound _ _) (S.levels.subset (le_max_right ..) hz)
    (subset_closure ⟨hv.strict _, hv.spread _⟩) le_rfl _

lemma loud {t : d.Tape A} (hd : d.Good r U t) (n : ℕ) (P : Reserve) :
    ∀ᶠ i in U.f, ∀ x, r.Court A n i x → d.Loud r (D i) P A t i x := by
  filter_upwards [eventually_all.mpr (hf.joint hD hr n),
    eventually_all.mpr (fun j : Fin t.length =>
      hf.note hD hr (hd (by rintro rfl; exact Fin.elim0 j)) n (t.get j))] with i hc hk x hx
  rintro (j | ⟨b,u⟩)
  · exact (hk j _ hx).1
  · exact (hc b _ hx u).1

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Clarity
