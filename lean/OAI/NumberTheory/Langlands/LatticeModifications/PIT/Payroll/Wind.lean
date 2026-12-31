module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Slide

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


variable {i j : Stamp M} {r t : Region M}

omit [Serre.Available] [AddCommGroup D] in
/-- Dependent rig indexing. -/
def Fly (u : Kite M i j) {a b} (g : Tape M a b) :=
  ∀ Z : ∀ {c d}, Tape M c d → Prop, u.Rig @Z → Z g

omit [Serre.Available] [AddCommGroup D] in
lemma fly_swap (u : Kite M i j) (P : Batch M.N → Prop)
    (h : ∀ {a b} (g : Tape M a b), Fly u g → (P a ↔ P b)) :
    P i.batch ↔ P j.batch := by
  rw [h u.la (fun _ w => w.1), h u.rb (fun _ w => w.2.2.1),
    ← h u.lm (fun _ w => w.2.1), ← h u.rm (fun _ w => w.2.2.2)]

namespace Firm
variable (v : Firm s o h B)
include v

omit [Serre.Available] in
lemma fly_seal (z : Stamp.Balanced s i j) (b : BankZone s.U r)
    {c d} {g : Tape M c d} (u : Fly (B i j r) g)
    (hp : FreeParcel s p) (i₀ : i.Fits s p.box) (j₀ : j.Fits s p.box) :
    Seal s o p.tag.width (g.wr p.box) := by
  intro a ya
  have l := hp.draftable v.w.pad (v.w.rates.white ya)
  obtain ⟨x,y,n⟩ := u _ (v.w.flies.firm z b _ _ l i₀ j₀)
  exact ⟨x,y,n,fun h => u _ ((v.w.protect ya h).lifts _ _ _ z b _ l i₀ j₀)⟩

lemma kite_swap (z : Stamp.Balanced s i j) (b : BankZone s.U r)
    (uf : f.Uses s.U t) (ap : ∀ᶠ a in s.U.f, Disjoint (r a) (t a))
    (hp : FreeParcel s p) (hq : FreeParcel s q)
    (ip : i.Fits s p.box) (iq : i.Fits s q.box)
    (jp : j.Fits s p.box) (jq : j.Fits s q.box) :
    Wage s o h (i.sheet D*p) (i.sheet D*q) k (f.wl i.batch) ↔
      Wage s o h (j.sheet D*p) (j.sheet D*q) k (f.wl j.batch) := by
  let e (c : Batch M.N) : Sheet M.N D := ⟨c,0⟩
  refine fly_swap (B i j r) (fun c => Wage s o h (e c*p) (e c*q) k (f.wl c)) ?_
  intro c d g u
  have ug := u _ (v.w.flies.support z b)
  refine v.span ug uf ap rfl ?_ ?_
  · show Seal s o (0+_) _
    rw [zero_add]
    exact v.fly_seal z b u hp ip jp
  · show Seal s o (0+_) _
    rw [zero_add]
    exact v.fly_seal z b u hq iq jq

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
