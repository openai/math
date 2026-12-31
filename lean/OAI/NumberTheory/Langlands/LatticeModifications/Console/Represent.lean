module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Corepresenting at a single display
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

/-- Projectivity. -/
def Lifts {C : Ac} [Abel C] (P : C) : Prop :=
  ∀ {X Y} (p : Mor X Y), p.Epic → ∀ f : Mor P Y, ∃ g, g ≫ₐ p = f

variable {J M W : Ac} [Abel M] [Abel W]

/-- Cell corepresents the functor on the PP envelope, is projective and sees
exactly raw arrows to generators. -/
structure Socket (j : AF J M) (E : AF M W) (c : J) (P : W) where
  pin : IsoA P (E (j c))
  reads (X) : Function.Bijective (fun f : Mor (j c) X => pin.hom ≫ₐ E.map f)
  lifts : Lifts (j c)
  full (x) : Function.Bijective (j.map (X := c) (Y := x))

/-- Determine the behavior of a cell at `E` by arrows into generators,
provided `E` reflects zero on arrows from that cell. -/
theorem Socket.make {j : AF J M} {E : AF M W} {c : J} {P : W}
    (hj : j.SubquotDense) (he : E.Exact) (hp : Lifts P) (u : IsoA P (E (j c)))
    (detect : ∀ {X} (f : Mor (j c) X), E.map f = 0 → f = 0)
    (free : ∀ x, Function.Bijective (fun f : Mor c x => u.hom ≫ₐ E.map (j.map f))) :
    Nonempty (Socket j E c P) := by
  let e (X : M) (f : Mor (j c) X) : Mor P (E X) := u.hom ≫ₐ E.map f
  have nat {X Y} (f) (g : Mor X Y) : e X f ≫ₐ E.map g = e Y (f ≫ₐ g) := by
    simp only [e, E.map_seq, Mor.seq_assoc]
  have inj X : Function.Injective (e X) := by
    intro f g h
    apply sub_eq_zero.mp
    exact detect _ (by rw [E.map_sub]; exact sub_eq_zero.mpr (u.hom_epic.cancel.mp h))
  have sur X : Function.Surjective (e X) := by
    intro k
    obtain ⟨x, Y, i, p, hi, hq⟩ := hj X
    obtain ⟨r, hr⟩ := hp (E.map p) (he.map_epic hq) k
    obtain ⟨a, ha⟩ := (free x).2 (r ≫ₐ E.map i)
    change e _ (j.map a) = _ at ha
    have kill : j.map a ≫ₐ i.range.proj = 0 := by
      apply inj
      rw [← nat, ha, Mor.seq_assoc, ← E.map_seq, i.seq_range_proj]
      simp [e]
    let f := i.exact_range.lift hi (j.map a) kill
    have hh : e Y f = r := by
      apply (he.map_monic hi).cancel.mp
      rw [nat, i.exact_range.lift_seq, ha]
    exact ⟨f ≫ₐ p, by rw [← nat, hh, hr]⟩
  refine ⟨⟨u, fun X => ⟨inj X, sur X⟩, ?_, fun x => ⟨?_, ?_⟩⟩⟩
  · intro X Y p h f
    obtain ⟨k, hk⟩ := hp _ (he.map_epic h) (e Y f)
    obtain ⟨g, hg⟩ := sur X k
    exact ⟨g, inj Y (by rw [← nat, hg, hk])⟩
  · intro f g h
    exact (free x).1 (congrArg (e _) h)
  · intro a
    obtain ⟨f, hf⟩ := (free x).2 (e _ a)
    exact ⟨f, inj _ hf⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Console
