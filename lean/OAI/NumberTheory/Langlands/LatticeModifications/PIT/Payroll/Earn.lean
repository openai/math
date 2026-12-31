module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Firm.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Recoat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


section
variable (s o h)

abbrev Bill (p q : Sheet M.N D) (k : Bool) (f : MX M p.box q.box) (x : Context M D) :=
  Wage s o h (x.sheet*p) (x.sheet*q) k (f.wl x.sheet.box)

def Earn (p q : Sheet M.N D) (k : Bool) (f : MX M p.box q.box) :=
  ¬ f.Same s.U 0 →
    ∀ x : Context M D, x.OK s → x.Use s p.box.use → x.Use s q.box.use → Bill s o h p q k f x

/-- Fresh-context upgrade. -/
def ClearSky :=
  ∀ {p q : Sheet M.N D} {k} {f : MX M p.box q.box} (A : I → Tokens),
    FreeParcel s p → FreeParcel s q → Held s A →
    (∀ x : Context M D, x.OK s → x.Use s p.box.use → x.Use s q.box.use →
      x.Use s A → Bill s o h p q k f x) →
    ∀ x : Context M D, x.OK s → x.Use s p.box.use → x.Use s q.box.use → Bill s o h p q k f x

end

namespace Earn

lemma zero (e : f.Same s.U 0) : Earn s o h p q k f :=
  fun n => (n e).elim

lemma same {g : MX M p.box q.box} (w : Earn s o h p q k f) (e : f.Same s.U g) :
    Earn s o h p q k g :=
  fun n x a b c => (w (fun z => n (e.symm.trans z)) x a b c).same (e.wl _)

lemma add {g : MX M p.box q.box} (w : Earn s o h p q k f) (z : Earn s o h p q k g) :
    Earn s o h p q k (f+g) := by
  by_cases e : f.Same s.U 0
  · apply z.same
    simpa using e.symm.add (.refl g)
  by_cases d : g.Same s.U 0
  · apply w.same
    simpa using (MX.Same.refl f).add d.symm
  intro _ x a b c
  rw [Bill,MX.wl_add]
  exact plus (w e x a b c) (z d x a b c)

end Earn

omit [Serre.Available] in
lemma dressed (hp : FreeParcel s p) {x : Context M D} (a : x.OK s) (b : x.Use s p.box.use) :
    Sound s (x.sheet*p) :=
  ⟨_,a.marked_mul hp b⟩

namespace Firm
variable (v : Firm s o h B)
include v

lemma bill_seq {g : MX M q.box r.box} {x}
    (w : Bill s o h p q k f x) (z : Bill s o h q r l g x) :
    Bill s o h p r (k||l) (f.seq g) x := by
  apply Wage.same (v.seq w z)
  rw [MX.wl_seq]

lemma compose (up : ClearSky s o h)
    (hp : FreeParcel s p) (hq : FreeParcel s q) (hr : FreeParcel s r)
    {g : MX M q.box r.box} (w : Earn s o h p q k f) (z : Earn s o h q r l g) :
    Earn s o h p r (k||l) (f.seq g) := by
  intro n
  refine up _ hp hr hq.usage ?_
  intro x a b c e
  refine v.bill_seq (w (fun h => n ?_) x a b e) (z (fun h => n ?_) x a e c)
  · simpa using h.seq (.refl g)
  · simpa using (MX.Same.refl f).seq h

lemma soften (hq : FreeParcel s q) (w : Earn s o h p q true f) :
    Earn s o h p q false f :=
  fun n x a b c => v.softer (dressed hq a c) (w n x a b c)

lemma scale (hq : FreeParcel s q) (w : Earn s o h p q k f) (d : ℚ) :
    Earn s o h p q k (d • f) := by
  intro n x a b c
  have e : ¬ f.Same s.U 0 := by
    intro z
    apply n
    have t := z.seq (.refl (d • MX.id _ _))
    simpa using t
  apply Wage.same (v.smul (dressed hq a c) (w e x a b c) d)
  rw [MX.wl_smul]

lemma still (hp : FreeParcel s p) (hq : FreeParcel s q) (e : p.tag = q.tag) :
    Earn s o h p q false f :=
  fun _ x a b c =>
    v.constant (dressed hp a b) (dressed hq a c) (congrArg (x.sheet.tag + ·) e)

lemma paygo (hp : FreeParcel s p) (hq : FreeParcel s q) (w : Earn s o h p q k f)
    (x : Context M D) (a : x.OK s) (b : x.Use s p.box.use) (c : x.Use s q.box.use)
    (ip : h.Live (x.sheet*p).tag) (iq : h.Live (x.sheet*q).tag) :
    (o.lease s).pass k (x.sheet*p) (x.sheet*q) (f.wl x.sheet.box) := by
  by_cases z : f.Same s.U 0
  · apply honor_zero
    simpa using z.wl x.sheet.box
  exact v.honor ⟨dressed hp a b,ip⟩ ⟨dressed hq a c,iq⟩ (w z x a b c)

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
