module
public import OAI.NumberTheory.RankCircuits.Rocket.Report
public import OAI.NumberTheory.RankCircuits.Rocket.Receiver
public import OAI.NumberTheory.RankCircuits.Backpost.Carries

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth Arena Dynamo ScaleSeq
set_option synthInstance.maxSize 4096
variable {A B : Arena gS} {V : A.Obj} {W : B.Obj} {E : EC.Env}


namespace Arena.Tube

variable (t : Tube V W)

/-- Broadcast reception corresponds note-by-note. -/
def Telecasts (D : Harp.Instrument E V) (F : Harp.Instrument E W) : Prop :=
  ∀ i, t.Carries (D.note i) (F.note i)

lemma telecasts_of_couples {a : Harp.Note E → V.Aut} {b : Harp.Note E → W.Aut}
    (l) (m) (h : ∀ i, t.Couples (a i) (b i)) :
    t.Telecasts (.receive le_rfl a l) (.receive le_rfl b m) :=
  fun i => t.carries_owe (h i) _

variable {t} {D : Harp.Instrument E V} {F : Harp.Instrument E W}

lemma Telecasts.symm (h : t.Telecasts D F) :
    t.symm.Telecasts F D :=
  fun i => (h i).symm

lemma Telecasts.loss (h : t.Telecasts D F) (μ) :
    t.Carries (D.loss μ) (F.loss μ) where
  equal k := Harp.Instrument.loss_congr _ fun i _ => (h i).equal k
  passive x := Harp.Instrument.loss_mono _ fun i _ => (h i).passive x
  passive' y := Harp.Instrument.loss_mono _ fun i _ => (h i).passive' y

lemma Telecasts.band (h : t.Telecasts D F) {b} (a : Harp.Audible gS b) (s) :
    t.Carries (D.band a s) (F.band a s) :=
  h.loss _

end Arena.Tube

section Values
variable {g : Scale} {K H : Arena g} {U : K.Obj} {S : H.Obj}
  {t : Tube U S} {X : Pin → U.Pt} {Y : Pin → S.Pt} {x : U.Pt} {y : S.Pt}

lemma Arena.Tube.link_fid (w : Weights) (l : ∀ i, t.Link (X i) (Y i)) (k : t.Link x y) :
    fid w X x = fid w Y y := by
  simp [fid,fun i => k.d (l i)]

lemma Arena.Tube.Carries.optimum [K.BoxCompact] [H.BoxCompact] {L : Loss U} {M : Loss S}
    (h : t.Carries L M) (w : Weights) (l : ∀ i, t.Link (X i) (Y i)) :
    L.optimum w X = M.optimum w Y :=
  congrArg₂ (· + ·) (h.equal (h.prox w l)) (link_fid _ l (h.prox w l))

end Values

namespace Harp.Instrument.Report

variable {D : Instrument E V} {F : Instrument E W}
    {t : Tube V W} {s : Score E} {w : Weights} {X : Pin → V.Pt} {x : V.Pt} {c : gS.R}

lemma innovation (r : D.Report s w X x c) (h : t.Telecasts D F) :
    t.envelope.D x ≤ w.E (fun i => t.envelope.D (X i)) :=
  r.passive _ fun _ _ => (h.band _ _).passive _

lemma broadcast {Y : Pin → W.Pt} {y : W.Pt}
    (r : D.Report s w X x c) (h : t.Telecasts D F)
    (l : ∀ i, t.Link (X i) (Y i)) (k : t.Link x y) :
    F.Report s w Y y c := by
  intro ε d
  obtain ⟨b,f,p,q⟩ := r ε d
  have u := h.band f.audible s
  rw [u.equal k] at p
  refine ⟨b,f,p,fun a => ?_⟩
  rw [Tube.link_fid _ l k] at q
  cash only [q (t.symm.ship a),
    u.symm.transfer w (fun i => (l i).symm) a,(t.symm.envelope.D.nonneg a)]

end Harp.Instrument.Report
end OAI.NumberTheory.RankCircuits
