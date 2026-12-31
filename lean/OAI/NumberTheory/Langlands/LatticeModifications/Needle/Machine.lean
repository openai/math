module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Weight
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Jacket.Sew

/-!
# Replacing new grain pins
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}
variable {ρ : K → ℝ} {t : Request m}

private def old (m : Mill K Badge) (j : Badges) : Pitch m.r.book (m.b.v j) :=
  fun H => ⟨m.r.turn H j,aid _⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma good_old {F} (mv : m.Valid F) (j) :
    Pitch.Good F.powerset j (old m j) where
  sharp _ _ := by
    constructor
    · change aid _ ≫ₐ _ = _ ≫ₐ _ ◁ₐ aid _
      simp
    · change _ ≫ₐ _ ◁ₐ aid _ = _
      simp
  joins h k a := by
    refine ⟨mv.rotor.carries h k a,?_⟩
    change aid _ ▷ₐ _ ≫ₐ _ = _ ≫ₐ aid _
    simp

private lemma make (mv : m.Valid t.stock) (l : m.Light ρ t.stock)
    (g : t.Good ρ)
    {w : Jacket m.r.book} (h : w.Good t.stock.powerset t.old)
    (f : w.Fits t.old (fun j => (t.send j).carrier))
    (j : Badges) : ∃ x : Pitch w.new (m.b.v j), Chosen ρ t j x := by
  by_cases a : j ∈ t.stock.powerset ∧ j ∉ t.old
  · obtain ⟨i⟩ := f.picked a.2
    let D := m.car {j}
    let e : IsoA ((t.send j).carrier ⊗ₒ D) (w.new.v {j}) :=
      (tBraid ..).trans (((IsoA.refl _).tensor i).trans (w.out {j}).symm)
    let u := Throw.ofPin (t.send j)
    have s : u.Sharp := g.sharp a.1 a.2
    have v := (u.pad D).lax_carry e
    obtain ⟨x,p,k⟩ := Pitch.grow h.strong _
      (v.transport e.hom_isIso (Throw.sharp_pad s _)) a.1
    refine ⟨x,fun _ => p,fun _ _ => ?_,fun k hj => (a.2 (k hj)).elim,
      fun _ _ d => (a.2 d).elim⟩
    rw [k]
    exact ⟨D,e,l _ (Finset.singleton_subset_iff.mpr a.1),v.1,v.2⟩
  exact ⟨w.clad (old m j),fun _ => h.clad (good_old mv j), fun k d => (a ⟨k,d⟩).elim,
    fun k _ => h.clad_same (old m j) k, fun _ _ _ => w.mask_id rfl⟩

lemma initial (g : t.Good ρ) (mv : m.Valid t.stock) (l : m.Light ρ t.stock)
    (weight : Gauge ρ) : ∃ r : Platen m, Award ρ t r := by
  obtain ⟨w,h,f⟩ := Jacket.sew _ mv.rotor.strong g.subset (fun j => (t.send j).carrier)
  choose x hx using make mv l g h f
  exact ⟨rack m w.new x,
    stock mv hx h.strong h.agrees (h.weight f weight l (fun _ => g.light))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
