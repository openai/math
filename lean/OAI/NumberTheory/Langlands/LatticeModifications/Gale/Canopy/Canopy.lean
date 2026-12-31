module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-!
# Changing marking on a canopy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}

open _root_.OAI.NumberTheory.Langlands.Witt

namespace Canopy

variable {q : l.Quake} {s : Bool} {D : Type} {x : D → q.String s} (j : l.J) {c : Canopy x}

def turn (c : Canopy x) : Canopy (fun d => q.shift j (x d)) where
  panel
    | .inl i, d => Gauge.map MF.of (l.field.gauge j) * (c.panel (.inl i) d : Mer p S.n S.Emb)
    | .inr i, d => c.panel (.inr i) d
  spur := c.spur.map (Stroke.carry (l.field.gauge j))
  port d := l.field.gauge j • c.port d

lemma turn_volt : (c.turn j).volt = c.volt := by
  funext d i
  unfold volt
  cases (q.arr s).panelEquiv.symm i with
  | inl k => exact Stroke.carry_voltage (a := c.face (.inl k)) (l.field.gauge j) d
  | inr _ => rfl

lemma Good.turn (h : c.Good P N) : (c.turn j).Good P N where
  face
    | .inl i => (h.face (.inl i)).carry (l.field.gauge j)
    | .inr i => h.face (.inr i)
  spur _ ha := by
    obtain ⟨a,hb,rfl⟩ := List.mem_map.mp ha
    exact (h.spur a hb).carry _
  walk := h.walk.carry _
  bound := by simpa [Canopy.turn] using h.bound

lemma Accent.turn {f ξ} (h : c.Accent X P r N f ξ) :
    (c.turn j).Accent X P r N f ξ where
  face
    | .inl i => (h.face (.inl i)).carry (l.field.gauge j)
    | .inr i => h.face (.inr i)
  spur _ ha := by
    obtain ⟨a,hb,rfl⟩ := List.mem_map.mp ha
    exact (h.spur a hb).imp fun _ ht => ht.carry _
  arrival := h.arrival.carry _

end Canopy
end OAI.NumberTheory.Langlands.LatticeModifications.Gale
