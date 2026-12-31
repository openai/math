module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Rack
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Weight
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Jacket.Sew

/-!
# Amplifying an award
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}
variable {ρ : K → ℝ} {t : Request m}

private lemma Chosen.clad {b : Book K Badges} {j : Badges} {x : Pitch b (m.b.v j)}
    (c : Chosen ρ t j x) (g : Gauge ρ) (E : K) (e : ρ E = 1)
    {w : Jacket b} (h : w.Good t.stock.powerset t.old)
    (f : w.Fits t.old (fun _ => E)) :
    Chosen ρ t j (w.clad x) where
  active a := h.clad (c.active a)
  fresh a d := by
    obtain ⟨i⟩ := f.picked d
    have l := (w.lax x {j}).inv
    exact reaches_trans g (c.fresh a d)
      ⟨_,(w.out {j}).symm,(g.iso i.symm).trans e,l.1,l.2⟩
  turn k j := (h.clad_same x k).trans (c.turn k j)
  mask k j d := w.mask_id (c.mask k j d)

/-- The padded incidence criterion for one packet. -/
def Padded (H : Finset Badges) (E : K) (r r' : Platen m) : Prop :=
  ∃ (D : K)
    (i : IsoA (r'.issue.car H) (r.issue.car H ⊗ₒ E ⊗ₒ D)),
    ∀ j ∈ H, Pin.Moves (r'.key.pin H j) ((r.key.pin H j).pad (E ⊗ₒ D)) i.hom

lemma inflate (mv : m.Valid t.stock) (sub : t.old ⊆ t.stock.powerset)
    (g : Gauge ρ) {r : Platen m} (a : Award ρ t r) (E : K) (e : ρ E = 1) :
    ∃ r', Award ρ t r' ∧
      ∀ H, H ⊆ t.stock.powerset → ¬ H ⊆ t.old → Padded H E r r' := by
  obtain ⟨w,h,f⟩ := Jacket.sew r.carrier a.valid.rotor.strong sub (fun _ => E)
  refine ⟨rack m w.new (fun j => w.clad (r.pitch j)), stock mv
    (fun j => (a.chosen j).clad g E e h f)
    h.strong (h.agrees.trans a.keeps.carrier)
    (h.weight f g a.light (fun _ _ _ => e)),?_⟩
  intro H k d
  obtain ⟨j,hj,nd⟩ := Finset.not_subset.mp d
  obtain ⟨i⟩ := f.picked nd
  have c := cat_sdiff (Finset.singleton_subset_iff.mpr hj)
  let v := ((i.tensor (.refl _)).trans (h.pad.mul_iso c k).iso).symm
  refine ⟨_,(w.out H).trans ((IsoA.refl _).tensor v),fun j _ => ?_⟩
  exact Throw.pin_moves.mpr
    ((w.lax (r.pitch j) H).seq ((r.pitch j H).lax_id.pad v.hom))

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
