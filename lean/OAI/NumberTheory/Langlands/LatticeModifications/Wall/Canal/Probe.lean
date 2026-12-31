module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Show

/-!
# Finite screens realizing probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {ι : Type}

structure Probe (S : Shape R) (D : Setting R) where
  r : Reed S
  scan : Scan D r
  valid : r.Valid

namespace Probe

def Spots (P : ι → Probe S D) (X : Screen D S) : Prop :=
  ∀ i, X.Sees (P i).scan

/-- Separation needed only on labels over the same inspector over k. -/
def Separates (P : ι → Probe S D) {r : Reed S} (q : Scan D r) : Prop :=
  ∀ (x : Inspector S R.home) d e,
    (∀ i, (P i).scan.pick x d = (P i).scan.pick x e) →
      q.pick x d = q.pick x e

lemma sees {r : Reed S} {p : Scan D r}
    {X Y : Screen D S} (s : X.Sees p) (h : X ≤ Y) : Y.Sees p := by
  obtain ⟨f,hf⟩ := s
  obtain ⟨a⟩ := h
  have ha : a.map.reed.Reads Y.reading.scan X.reading.scan := a.reads
  exact ⟨_,ha.trans hf⟩

variable [ScanAPI R] [ScreenAPI R] [Finite ι]

lemma spots (P : ι → Probe S D) (n : ℕ) :
    ∃ X : Screen D S, X.Valid ∧ n ≤ X.level ∧ Spots P X := by
  let := Fintype.ofFinite ι
  classical
  suffices ∀ s : Finset ι, ∃ X : Screen D S, X.Valid ∧ n ≤ X.level ∧
      ∀ i ∈ s, X.Sees (P i).scan by
    simpa [Spots] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨X,h⟩ := ScreenAPI.any D S
    obtain ⟨Y,k,_,e⟩ := ScreenAPI.raise h (le_max_left _ n)
    exact ⟨Y, k, by rw [e]; exact le_max_right .., by simp⟩
  | @insert i s _ ih =>
    obtain ⟨X,h,e,m⟩ := ih
    obtain ⟨Y,k,r⟩ := ScanAPI.realize (P i).scan (P i).valid
    obtain ⟨Z,l,u,v⟩ := ScreenAPI.join h k
    refine ⟨Z,l,e.trans (Screen.level_le u), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact sees r v
    · exact sees (m j hj) u

lemma spots_more (P : ι → Probe S D) {r : Reed S} (q : Scan D r) (v : r.Valid) :
    ∃ X : Screen D S, X.Valid ∧ Spots P X ∧ X.Sees q := by
  let M : Option ι → Probe S D
    | none => ⟨r,q,v⟩
    | some i => P i
  obtain ⟨X,h,_,s⟩ := spots M 0
  exact ⟨X,h,fun i => s (.some i), s .none⟩

end Probe

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
