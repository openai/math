module

public import OAI.NumberTheory.Langlands.Search.Upper.Chronicle
public import OAI.NumberTheory.Langlands.Search.Output
public import OAI.NumberTheory.Langlands.Search.LiftApi
import OAI.NumberTheory.Langlands.Search.Upper.Listener.Recognize
import OAI.NumberTheory.Langlands.Search.Upper.Listener.Landing
import OAI.NumberTheory.Langlands.Search.Upper.Rigidity
import OAI.NumberTheory.Langlands.SliceLaw

/-!
# At the height-zero search cut
-/

namespace OAI.NumberTheory.Langlands.Search.Upper

variable {I : Type} {d : Setup I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
  {H : ∀ w : d.Ω, Score (L w.2) → Score (S w)}
  {b : ∀ w, S w → EReal}
  {x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)}

public theorem receipt [LiftResults] (c : Chronicle d H b x) :
    SearchOutput d H b x where
  pos := (c.conditions 0).pos
  size := by
    have h := (c.conditions 0).size
    rw [show E 0 = 1 by simp [E]] at h
    exact h
  size_band := c.size_band
  cost := c.cost
  l2 := c.input.lift.mono fun _ lift _ hf => (lift.props.l2 hf).slice _
  lower_tail := (c.conditions 0).lower_tail
  upper_tail := (c.conditions 0).upper_tail
  arrival {M} _ _ _ {t} dest pos := by
    let R : Listener d H b x 0 := { c, M, t, dest, pos }
    exact ⟨R.has, R.capped, R.second⟩
  reception {A M} _ _ _ _ _ _ {s t} orig dest mass pos := by
    let R : Listener d H b x 0 := { c, M, t, dest, pos := mass ▸ pos }
    exact ⟨Rigidity.signal mass (R.basic orig mass), R.of_credit orig mass⟩

end OAI.NumberTheory.Langlands.Search.Upper
