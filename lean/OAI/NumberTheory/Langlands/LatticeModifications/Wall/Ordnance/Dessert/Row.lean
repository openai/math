module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Piece
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightFine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Unwind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.LitProof

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp WT Setting

def Row (D : Setting R) (a t : ℕ) (V : Subgroup R.JAll) (c : Set D.D) :=
  V ≤ R.keystone t ∧ D.plaques.Coin V (R.border a) c

variable {D : Setting R}

abbrev dab (t : ℕ) (δ : ℤ) (c : Set D.D) :=
  Dye.one δ (Plaques.flood (R.keystone t) c)

abbrev pickRow [ReelBase R] {a l : ℕ} (y : Years S a l) (i : R.I) (δ : ℤ) (c : Set D.D) :=
  pick y i (dab y.val.t δ c)

variable [R.Valid] {a t : ℕ} {V : Subgroup R.JAll} {c : Set D.D}

lemma row_fine (p : D.Portrait) : AfterFine D (Row D a t) :=
  ⟨‹_›,p,_,(R.isCO_keystone t).mem_nhds,_,R.compact_border a,
    fun _ hj i => (hj i).2,fun _ _ e _ h => ⟨e,h⟩⟩

lemma Row.ok (h : Row D a t V c) (δ) {u} (e : u ≤ t) :
    (dab u δ c).Ok (R.keystone u) (R.border a) :=
  Dye.ok_one _ (h.2.pay (patrol ..) (R.isCO_keystone _) (h.1.trans (antitone R e)))

omit [R.Valid] in
lemma read_dab (δ) (c : Set D.D) {u} (e : u ≤ t) :
    (dab t δ c).Reads 1 0 some (dab u δ c) (R.keystone u) := by
  simpa only [add_zero] using reads_flood δ 0 (antitone R e) c

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
