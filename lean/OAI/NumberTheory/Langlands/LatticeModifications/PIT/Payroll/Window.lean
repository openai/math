module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}


/-- Ward and geometry. -/
structure Firm (s : Station I) (o : Office M D) (h : Heading D ι) (B : Kite.Provider M) :
    Prop where
  w : Ward s o.duo h B
  valid : h.Valid s.F

/-- Common-marker quality on the whole batch. -/
abbrev Sound (s : Station I) (p : Sheet M.N D) := ∃ m, Marked s m p

section
variable (s o)

abbrev Zone (p : Sheet M.N D) (a : D) := o.duo.zone p.tag.width a

variable [Serre.Available.{0}]

abbrev cap (p : Sheet M.N D) (a : D) (c : Bool) :=
  (o.duo.cut a c).airClaim s (Office.forms M p.box)

@[instance_reducible]
def window (p : Sheet M.N D) : Booth D (airObj s o.lamp p.box) where
  admits b := Zone o p (b+p.tag.yaw)
  cut b := cap s o p (b+p.tag.yaw)

abbrev Wage (h : Heading D ι) (p q : Sheet M.N D)
    (k : Bool) (f : MX M p.box q.box) :=
  Toll h.relax (window s o p) (window s o q) k (o.airMap s f)
end

namespace Firm
variable (v : Firm s o h B)
include v

variable {a b : D}

lemma swarm (hp : Sound s p) (z : Zone o p a) :
    Swarm s p.tag.width p.box :=
  hp.choose_spec.swarm v.w.pad (v.w.rates.white z)

lemma forms (hp : Sound s p) (z : Zone o p a) :
    Receipts.Valid s.U (Office.forms M p.box) :=
  (v.swarm hp z).forms v.w.toAnchor.wealth

lemma lit (p : Sheet M.N D) (l : h.Live p.tag) : Zone o p p.tag.yaw :=
  v.w.rates.zone l

variable [Serre.Available.{0}]

lemma order (hp : Sound s p) (z : Zone o p a)
    {P Q : Plate o.lamp} (le : OrdLE s p.tag.width P Q) :
    P.airClaim s (Office.forms M p.box) ≤ Q.airClaim s (Office.forms M p.box) :=
  (subtle_iff_air _ _ _ _).mp
    ((Meter.short P Q).waive v.w.toAnchor (v.w.rates.white z)
      hp.choose_spec (v.forms hp z) (fun _ hm _ => le _ _ hm))

lemma low (hp : Sound s p) (z : Zone o p a) :
    cap s o p a true ≤ cap s o p a false :=
  v.order hp z (v.w.rates.low z)

lemma anti (hp : Sound s p) (za : Zone o p a) (zb : Zone o p b)
    (t : h.relax a b) (c) :
    cap s o p a c ≤ cap s o p b c :=
  v.order hp za (v.w.rates.anti za zb t c)

lemma equal (hp : Sound s p) (z : Zone o p a) (c)
    (r : Receipts M p.box) (hr : Receipts.Valid s.U r) :
    (o.duo.cut a c).airClaim s r = cap s o p a c := by
  have e := (Tape.sends_iff_air _ _ _ _).mp
    ((v.w.protect z c).tight (v.swarm hp z) (v.swarm hp z) ((MX.id _ _).tape o.mask))
  rw [o.toViewer.tape_airMap,o.toViewer.airMap_id] at e
  simp only [Mor.aid_push] at e
  exact le_antisymm (e _ _ hr (v.forms hp z)) (e _ _ (v.forms hp z) hr)

lemma sends_iff (hp : Sound s p) (hq : Sound s q) (za : Zone o p a) (zb : Zone o q b)
    (f : Tape M p.box q.box) (c d) :
    f.Sends s (o.duo.cut a c) (o.duo.cut b d) ↔
      (f.airMap s o.lamp).push (cap s o p a c) ≤ cap s o q b d := by
  rw [Tape.sends_iff_air]
  refine ⟨fun h => h _ _ (v.forms hp za) (v.forms hq zb), ?_⟩
  intro h r t hr ht
  rw [v.equal hp za _ _ hr,v.equal hq zb _ _ ht]
  exact h

lemma honor (lp : Lit s h p) (lq : Lit s h q)
    {k} {f : MX M p.box q.box} (w : Wage s o h p q k f) :
    (o.lease s).pass k p q f := by
  intro c
  refine (v.sends_iff lp.1 lq.1 (v.lit _ lp.2) (v.lit _ lq.2) _ _ _).mpr ?_
  rw [o.toViewer.tape_airMap, ← zero_add p.tag.yaw]
  refine w.send (a := 0) ?_ c ?_
  · show Zone o p (0 + _)
    rw [zero_add]
    exact v.lit _ lp.2
  · intro b z t
    refine v.anti lq.1 z (v.lit _ lq.2) ?_ _
    simpa [PIT.Heading.relax] using t

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
