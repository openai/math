module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Tracks
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Firm.Flow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.AnnualProof

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {n : ℕ} {J : I → Type} {i : I}
variable {X : Board M D n} {d : Entry I D}


structure Vehicle (s : Station I) (o : Office M D) (h : Heading D ι)
    (X : Board M D n) (r : Seats X J) (d : Entry I D) : Prop where
  ok : ∀ u, FreeParcel s (X.obj u)
  tag : ∀ u, (X.obj u).tag = (X.obj ⊥).tag + level u • d
  tracks : Tracks o X r
  drive (u : Pick s.U J) :
    ∃ (Y : Fin n → I → Tokens) (E : Battery M) (f : ∀ k, Op (Y k) E),
      RunsFee s s.Open o.duo h d.width d.yaw f ∧
        ∀ᶠ i in s.U.f, ∀ hi, Driven o X r i (u.at hi) f

abbrev tilt (X : Board M D n) (a : D) : Board M D n :=
  ⟨fun u => (X.obj u).tilt a, X.map⟩

lemma tiltable {p : Sheet M.N D} (hp : FreeParcel s p) (d : D) :
    FreeParcel s (p.tilt d) where
  allowed := hp.allowed
  approaches := by simpa [Sheet.tilt, Sheet.as, Entry.pure] using hp.approaches
  term := by simpa [Sheet.tilt, Sheet.as, Entry.pure] using hp.term
  usage := hp.usage
  bound := hp.bound

namespace Vehicle
variable {r : Seats X J} (w : Vehicle s o h X r d)
include w

lemma tilted (a) : Vehicle s o h (tilt X a) r d where
  ok v := tiltable (w.ok v) _
  tag u := by
    show (X.obj u).tag + _ = (X.obj _).tag + _ + _
    rw [w.tag u,add_right_comm]
  tracks := w.tracks
  drive := w.drive


lemma raises {u z} {f : MX M (X.obj u).box (X.obj z).box}
    (nz : ¬ f.Same s.U 0) :
    o.duo.Raises d.width d.yaw := by
  by_contra fail
  have vacant : ∀ᶠ i in s.U.f, ∀ _ : J i, False := by
    apply Pick.test
    intro j
    obtain ⟨_,_,_,c,_⟩ := w.drive j
    exact (fail c.raises).elim
  refine nz (vacant.mono ?_)
  intro i none mask
  funext j
  exact (none ((r u i).symm j)).elim

lemma sponsorEdge (x : Sheet M.N D) {u z} (e : Edge u z)
    {t a} (l : o.duo.zone t a) (b) :
    Sponsor s t (tapes o (X.wl x) _ _ e) (o.duo.cut a b) (o.duo.cut (a+d.yaw) b)
      (links r x u) (links r x z) := by
  intro j
  obtain ⟨Y,E,f,c,g⟩ := w.drive (j.map fun _ k => k.2)
  refine ⟨_,E,f e.step.choose,c.pay l _ _,?_⟩
  exact g.mono fun i h hi => ((h hi).linksSpin (u := j.at hi)).audible e


variable [∀ i, Fintype (J i)]

lemma fees [Serre.Available.{0}] (v : Firm s o h B) : Fees s o h X := by
  intro u z e nz x l a b
  have ha := l.marked_mul (w.ok u) a
  have hb := l.marked_mul (w.ok z) b
  refine v.flow ⟨_,ha⟩ ⟨_,hb⟩ ?_ (w.raises nz) ?_
  · show _ + (X.obj u).tag + d = _ + (X.obj z).tag
    rw [w.tag u,w.tag z,e.level,add_smul,one_smul]
    simp only [add_assoc]
  · intro y l c
    rw [Bool.or_false]
    intro _ _ r t
    exact sponsored (J := Groups x.sheet J)
      v.w.toAdjusted (annual _) v.w.full
      (Eventually.of_forall fun i => w.tracks.links _ i _ _ e)
      ha hb (v.w.rates.white l) (w.sponsorEdge _ e l c) r t

end Vehicle

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
