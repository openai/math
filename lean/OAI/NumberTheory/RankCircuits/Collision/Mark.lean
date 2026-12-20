/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Show
public import OAI.NumberTheory.RankCircuits.Torque.Game.Marker

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)

namespace Assembly.Cab

variable (d : Recipe) (q : Strip) (j : ℕ) (ε : ℝˢ)

def word : Steps z := markMany d q j ε (hpGet F.air.mix)
def mark (s : Slot) := F.torch.mast s (F.word d q j ε)

@[legal] theorem legal_word : Legal (F.word d q j) := by unfold word; legal
@[legal] theorem legal_mark : Legal (F.mark d q j) := by unfold mark; legal

lemma word_eq : F.word d q j ε = icomp (marker d q j ε) (hpGet F.air.mix) := rfl

lemma mark_eq (s) : F.mark d q j ε s = F.torch.mast s (F.word d q j ε) := rfl

lemma word_independent (h : 0 < j ∨ d.rank = true) (q') :
    F.word d q j ε = F.word d q' j ε := by
  rw [word_eq,word_eq]
  have p : ∀ i, marker d q j ε i = marker d q' j ε i :=
    fun i => marker_independent _ _ _ h _ _ _ _ rfl
  congr 1
  standardize with p
  exact funext p

lemma mark_independent (h : 0 < j ∨ d.rank = true) (q') :
    F.mark d q j ε = F.mark d q' j ε := by
  funext s; rw [mark_eq,mark_eq,F.word_independent d q j ε h q']

lemma word_load (h : Eps ε) : LoadsRaw (F.word d q j ε) :=
  markMany_loads _ _ _ h.1.le h.2.1 _

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
