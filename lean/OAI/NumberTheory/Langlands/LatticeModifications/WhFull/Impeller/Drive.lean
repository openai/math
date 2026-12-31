module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Cinder
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TapeSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SeaPatrol
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Paying from squeeze

Arbitrary tapes on spark packets, and the word-level mint criterion.
Compare `Aboard.tight` for the former.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

open PIT FullTest Supply Filter

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {P : Plate p} {x : Qty} {y : Col → ℝ} {m : I → Marker} {a b : Batch M.N}

abbrev markAll (a : Batch M.N) (m : I → Marker) : Stamping a := fun i _ => m i

lemma right (h : Spark s x y m a) : ∀ᶠ i in s.U.f, (markAll a m).Right i :=
  align h.toTwinkle

lemma manifest (h : Spark s x y m a) (k : s.Adjusted) {C}
    (sp : RoleSpare s.U C) (st : ∀ i, a.use i ⊆ C i) :
    (markAll a m).skiff.Manifest s (.one I) C x where
  bound := by
    obtain ⟨K, e⟩ := budget h.toTwinkle
    refine ⟨K, e.mono fun i b => ?_⟩
    change _ ≤ K * 1
    rw [mul_one]
    exact b
  roll W n e := (h.roll k W n e).1
  spare := sp
  stowed := .of_forall fun i j => (a.subset_use i j).trans (st i)

public theorem send {f : Tape M a b}
    (k : Aboard s p) (sq : Squeeze s x x P P)
    (ha : Spark s x y m a) (hb : Spark s x y m b) :
    f.Sends s P P := by
  intro r t er et
  have sp := ha.spare.union hb.spare
  have u := manifest ha k.toAdjusted sp fun _ => Finset.subset_union_left
  have v := manifest hb k.toAdjusted sp fun _ => Finset.subset_union_right
  have fair := f.fair (right ha) (right hb) u v
  have e := (Tonnage.one_zero _).mp ((Stamping.good u k er).sends (Stamping.good v k et)
    k.toAdjusted k.full fair sq)
  apply e.congr'
  filter_upwards [right ha, right hb] with i a b
  exact f.sent _ _ P P r t i (k.full i) a b

public theorem earn (k : Aboard s p) (sq : Squeeze s x x P P) :
    Cinder s x y m P := by
  intro A D B ha hb fits allowed _ width g mint r t er et
  constructor
  · exact (k.tight sq).kick k.full ha.toMark hb.toMark ha.spare hb.spare fits g er et
  · have v := k.vacant allowed width mint
    have patrol : Patrol s (RoleSpare s.U) p g := fun _ _ h _ f => v.kick_mark h f
    exact patrol.solo k ha.toMark hb.toMark hb.spare fits (fun _ => rfl) sq er et

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
