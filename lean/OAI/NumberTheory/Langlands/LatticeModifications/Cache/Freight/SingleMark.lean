module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Keels
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Orbit

/-! One-marker kite arrows. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


variable {s : PIT.Station I} {a b : Stamp M} {R : Region M} {c : Batch M.N}

theorem stamp_glide {U} (e : a.mark = b.mark) (bank : BankZone U R) :
    ∃ f : Tape M a.batch b.batch, f.Glides U ∧ f.Uses U R := by
  cases a; cases b
  rename_i m p n q
  change m = n at e
  subst n
  obtain ⟨g,h⟩ := Shoot.rises_wire bank ⟨(Stamp.mk m p).text,0⟩ p q
  exact ⟨g.tape,h.glides,(shoot_uses _).mpr h.supported⟩

private theorem moments (pad : 0 ≤ s.pad) {x y}
    (near : Near s y x) (cargo : Sack.Freight s y c)
    (sc : a.Scaled s 1) (fit : a.Fits s c) :
    Moment s (a.batch.mul c) x (0+y) a.mark (1 * rank M s.U c) :=
  (show Moment s a.batch 0 0 a.mark 1 from
    Libration.moment pad (sc.marked (D := ℤ)) sc.hasMass).wr cargo
    (((fit_fresh fit).and fit).mono fun _ h => ⟨h.1.symm, fun _ => h.2⟩)
    (by rw [zero_add]; exact near)

theorem glide_through [TowKit] {p : Lamps M} (k : Aboard s p)
    (u : a.Scaled s 1) (v : b.Scaled s 1) (e : a.mark = b.mark)
    {f : Tape M a.batch b.batch} (gf : f.Glides s.U)
    {x} (pays : Draftable s x c) (i : a.Fits s c) (j : b.Fits s c) :
    Swarm s x (a.batch.mul c) ∧ Swarm s x (b.batch.mul c) ∧
    (f.wr c).Neutral s p := by
  obtain ⟨_,n,t⟩ := pays.freight
  have w := pays.white
  have l := moments k.pad n t u i
  have r := moments k.pad n t v j
  rw [e] at l
  exact ⟨l.swarm w,r.swarm w,(TowKit.glide s M k l r w (by simp [Abuts])
    (.of_forall fun _ => le_rfl)
    (gf.wr t.clean ((fit_fresh i).mono fun _ h => h.symm)
      ((fit_fresh j).mono fun _ h => h.symm))).1⟩
