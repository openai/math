module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.SingleMark

/-! Dry stamp: every flight preserves levels. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine Tube

/-- Use in addition to a Scrip hypothesis. -/
def Dry (s : PIT.Station I) (p : Lamps M)
    (a b : Stamp M) (r : Road a.batch b.batch) :=
  ∀ {D : Type} [AddCommGroup D] {u v : Sheet M.N D},
    0 ≤ s.pad → s.F.Nonempty → (∀ i, (p i).Good) →
    Flight s a u v → Flight s b u v →
    r.All (fun f => Even s p (u.tag.width + v.tag.width) a.mark
      ((f.wr u.box).wr v.box))

variable {s : PIT.Station I} {p : Lamps M}
variable {a b : Stamp M} {R : Region M}

theorem dry_rest : Dry s p a a (rest _) := by
  intro D _ u v pad ne good x y
  have h := Scrip.flight (Scrip.rest (R := ⊥)) pad ne good x y
  change Even ..
  refine ⟨⟨_,_,_,x.swell,x.swell,.of_forall fun _ => le_rfl⟩, ?_⟩
  exact (show Buoyant .. from h).neutral

theorem dry_kite [TowKit] (k : Aboard s p)
    (u : a.Scaled s 1) (v : b.Scaled s 1) (e : a.mark = b.mark)
    (bank : BankZone s.U R) :
    ∃ z : Kite M a b, z.OpenSky s p R ∧ Dry s p a b (kiteRoad z) := by
  obtain ⟨f,g,i⟩ := stamp_glide e bank
  obtain ⟨h,d,j⟩ := stamp_glide (a := b) rfl bank
  let z : Kite M a b := ⟨_,_,_,f,h,h,h⟩
  refine ⟨z,⟨⟨i,j,j,j⟩,?_⟩,?_⟩
  · intro x c pays af bf
    have t := glide_through k v v rfl d pays bf bf
    exact ⟨glide_through k u v e g pays af bf,t,t,t⟩
  · intro _ _ _ _ _ _ _ x y
    rw [all_kiteRoad]
    have t := y.kick k y rfl d
    -- don't rewrite the stamp index
    rw [← e] at t
    exact ⟨x.kick k y e g,t,t,t⟩

