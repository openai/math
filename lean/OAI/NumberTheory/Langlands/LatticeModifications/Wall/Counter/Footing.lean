module

public import OAI.NumberTheory.Langlands.LatticeModifications.CounterLedger
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank

/-!
# The standard presentation stage of a counter

For comparing several paid stages we *don't* typically need to enlarge
a plank by rays from earlier planks. The display at each counter is
itself over the whole cone, and to sell into it from a showcase we
only need a source plank. Here we fix a choice once and for all.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open Lab

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] (Q : Counter S σ)

/-- Full plank with widths included. -/
def footing : Plank Q.ι :=
  Plank.start Q.cone ⊔ (Plank.axes σ).map Q.hor

lemma full_footing : Q.footing.Full :=
  (Plank.full_start _).mono le_sup_left

lemma safe_footing : Q.dir.old.Safe (orthant σ) Q.footing.cone :=
  Q.full_footing.safe_orthant Q.hor le_sup_right

variable {Q}

lemma Healthy.live_footing (h : Q.Healthy) : Q.footing.All (fun x => Q.Live (qr x)) := by
  refine Plank.All.sup ((Plank.all_start _).mono (fun x y => h.gold_live (h.pos.mp y))) ?_
  intro x hx
  obtain ⟨_,hy,rfl⟩ := Plank.mem_map.mp hx
  obtain ⟨i,rfl⟩ := Plank.mem_ofFamily.mp hy
  rw [← hor_qr]
  classical
  apply h.hor_live
  · intro j
    by_cases e : j = i
    · subst j
      simp [Euler.axis]
    · simp [Euler.axis,e]
  · intro he
    have := congrFun he i
    simp [Euler.axis] at this

lemma Healthy.tube_footing (h : Q.Healthy) : Q.footing.cone.tube ⊆ Q.cone.tube :=
  fun _ a => Q.full_footing.pos_le (h.live_footing.mono (fun _ y => h.nn.mpr y.1)) _ a


variable {F : Supply.Face} {Q : Counter S F}

lemma Healthy.open_footing (h : Q.Healthy) :
    Q.footing.All Q.ledger.openAt :=
  fun x hx => (Q.live_iff).mpr ⟨Q.ledger.supports_width x,
    by rw [Ledger.label_self]; exact h.live_footing x hx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
