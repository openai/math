/- Changed for OAI.NumberTheory.EllipticRank (owe-letter realization). -/
module
public import OAI.NumberTheory.RankCircuits.Harp.Instrument
public import OAI.NumberTheory.RankCircuits.Flags.Drop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth ScaleSeq Igneous Arena
set_option synthInstance.maxSize 4096
variable {E : EC.Env} {G : Scale} {A B : Arena G} {V : A.Obj} {W : B.Obj}

/-- Instrument playing notes via prescribed isometries. -/
def receive (m : gS ≤ G) (t : Note E → V.Aut)
    (l : Legal t := by legal) : Instrument E V where
  note i := Loss.owe (t i) (-G.res' (offset i) (by trop))
  jingle i := (t i,-G.res' (offset i) (by trop))
  jingleL := by legal
  jingles _ := rfl
  legal_note := by legal

lemma receive_note (m : gS ≤ G) (t : Note E → V.Aut) (l) (i x) :
    (receive m t l).note i x = (t i x).owe x (-G.res (offset i)) := by
  unfold receive; dsimp only
  rw [Loss.owe_apply,Scale.res',min_eq_left (by rtrop)]

lemma loss_eval (D : Instrument E V) (μ : Mix G (Note E)) (x) :
    D.loss μ x = μ.eval (fun i => D.note i x) :=
  μ.loss_apply _ D.legal_note x


variable {D : Instrument E V} {F : Instrument E W} {x : V.Pt} {y : W.Pt}

lemma loss_mono (μ : Mix G (Note E))
    (p : ∀ i ∈ μ.supp, D.note i x ≤ F.note i y) :
    D.loss μ x ≤ F.loss μ y := by
  rw [loss_eval,loss_eval]
  exact reval_mono_on (f := fun i => D.note i x) (g := fun i => F.note i y) μ.raw (by legal) (by legal) p

lemma loss_congr (μ : Mix G (Note E))
    (p : ∀ i ∈ μ.supp, D.note i x = F.note i y) :
    D.loss μ x = F.loss μ y :=
  le_antisymm (loss_mono _ fun i m => (p i m).le) (loss_mono _ fun i m => (p i m).ge)

lemma loss_zero (μ : Mix G (Note E))
    (p : ∀ i ∈ μ.supp, D.note i x = 0) :
    D.loss μ x = 0 :=
  (loss_congr _ fun i m => (p i m).trans (D.note i).zero.symm).trans (D.loss μ).zero

lemma tracks_loss {H : Scale} (m : G ≤ H) {C : Arena H} {U : C.Obj} {L : Instrument E U}
    {z : U.Pt} (μ : Mix G (Note E))
    (p : ∀ i ∈ μ.supp, Tracks (L.note i z) (D.note i x)) :
    Tracks (L.loss (μ.lift m) z) (D.loss μ x) := by
  rw [loss_eval,loss_eval]
  rtrop only [μ.lift_approx m (f := fun i => D.note i x) (g := fun i => L.note i z)
    (by legal) (fun i h => by rtrop only [p i h])]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
