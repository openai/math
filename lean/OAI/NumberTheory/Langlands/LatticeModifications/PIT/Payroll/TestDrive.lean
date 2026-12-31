module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Vehicle

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {n : ℕ} {J : I → Type} {i : I}
variable {X : Board M D n} {d : Entry I D}


/-- Gap checker at given vertex labels. It suffices to check on the
uncontextualized columns (the labels do have context shift!). -/
def TestDrive (s : Station I) (o : Office M D) (X : Board M D n) (r : Seats X J)
    (t : Qty) (a : Vtx n → D) (need : Vtx n → Prop) (k : ℕ) :=
  ∀ u : Pick s.U J, ∃ (Y : Fin n → I → Tokens) (E : Battery M) (f : ∀ c, Op (Y c) E),
    Checks s t (fun v => o.duo.hi (a v)) (fun v => o.duo.lo (a v)) f need k ∧
      ∀ᶠ i in s.U.f, ∀ hi, Driven o X r i (u.at hi) f

variable {r : Seats X J} {t : Qty} {a : Vtx n → D} {need : Vtx n → Prop} {k : ℕ}

abbrev width (X : Board M D n) := (X.obj ⊥).tag.width
abbrev yaw (X : Board M D n) (u) := (X.obj u).tag.yaw

lemma TestDrive.box (v : TestDrive s o X r t a need k) (x : Sheet M.N D) :
    SponsorBox s t (tapes o (X.wl x)) (fun u => o.duo.hi (a u)) (fun u => o.duo.lo (a u))
      (links r x) need k := by
  intro j
  obtain ⟨Y,E,f,c,g⟩ := v (j.map fun _ k => k.2)
  exact ⟨Y,E,f,c,g.mono fun i h hi => ((h hi).linksSpin (u := j.at hi)).choir⟩


lemma Firm.test [∀ i, Fintype (J i)] (v : Firm s o h B)
    (ok : ∀ u, FreeParcel s (X.obj u)) (tracks : Tracks o X r)
    {x : Context M D} (l : x.OK s) (fresh : ∀ u, x.Use s (X.obj u).box.use)
    (live : ∀ u, need u → h.Live ((X.wl x.sheet).obj u).tag)
    (test : TestDrive s o X r (width (X.wl x.sheet)) (yaw (X.wl x.sheet)) need k) :
    o.gapFee s (X.wl x.sheet) k := by
  let W := X.wl x.sheet
  exact sponsored_box (a := W.obj) (R := fun u => Office.forms M (W.obj u).box)
    v.w.toAdjusted (annual _) v.w.full (Eventually.of_forall (tracks.links x.sheet))
    (fun u => l.marked_mul (ok u) (fresh u)) (test.box x.sheet)
    (fun u a => v.forms (dressed (ok u) l (fresh u)) (v.lit _ (live u a)))

namespace Vehicle
variable (w : Vehicle s o h X r d)
include w

lemma test (white : s.F.White t) {b}
    (live : ∀ u : Vtx n, h.live (t + level u • d.width) (b + level u • d.yaw)) :
    TestDrive s o X r t (fun u => b + level u • d.yaw) (fun _ => True) k := by
  intro j
  obtain ⟨Y,E,f,c,g⟩ := w.drive j
  exact ⟨Y,E,f,checks white (c.cube _ _ live),g⟩


lemma gap [∀ i, Fintype (J i)] (v : Firm s o h B)
    {x : Context M D} (l : x.OK s) (fresh : ∀ u, x.Use s (X.obj u).box.use)
    (live : (X.wl x.sheet).Live h) :
    o.gapFee s (X.wl x.sheet) k := by
  let W := X.wl x.sheet
  have tag (u) : (W.obj u).tag = (W.obj ⊥).tag + level u • d := by
    show _ + (X.obj u).tag = (_ + _) + _
    rw [w.tag u,← add_assoc]
  have y : yaw W = fun u => yaw W ⊥ + level u • d.yaw := by
    funext u
    unfold yaw
    rw [tag u]
    rfl
  apply v.test (need := fun _ => True) w.ok w.tracks l fresh (fun u _ => live u)
  rw [y]
  apply w.test (v.w.rates.white (v.lit _ (live ⊥)))
  intro u
  have a : h.Live (W.obj u).tag := live u
  rw [tag u] at a
  exact a

end Vehicle

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
