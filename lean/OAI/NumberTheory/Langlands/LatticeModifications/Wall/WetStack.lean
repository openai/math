module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.ReedStack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sheeting

/-! # Joining observations -/
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Reed

variable {R : Roster} [ScanAPI R] [Rainy R] {S : Shape R} {D : Setting R}

public structure Splitting (S : Shape R) : Prop where
  raw (l : ℕ) : (raw S l).Valid
  together {r s : Reed S} (h) : r.Valid → s.Valid → (r.together s h).Valid

lemma pairScreen (k : Splitting S)
    {X Y : Screen D S} (hx : X.Valid) (hy : Y.Valid)
    (h : (Y.level : ℕ∞) ≤ X.level) :
    ∃ Z : Screen D S, Z.Valid ∧ X ≤ Z ∧ Y ≤ Z := by
  obtain ⟨Z,hz,⟨f,p⟩,_⟩ := Rainy.realize (jointScan h X.reading.scan Y.reading.scan)
    (k.together h (ScanAPI.sp hx) (ScanAPI.sp hy))
  refine ⟨Z,hz,?_,?_⟩
  · let m := f.trans (jointLeft ..)
    refine ⟨⟨_,rfl,m.needs hx 1 ?_⟩⟩
    exact p.trans (fun _ _ _ _ => rfl)
  · let m := f.trans (jointRight ..)
    refine ⟨⟨_,rfl,m.needs hy 1 ?_⟩⟩
    exact p.trans (fun _ _ _ _ => rfl)


public lemma screen_of_split [ExhibitAPI R] (k : ∀ S : Shape R, Splitting S) :
    ScreenAPI R where
  exhibit := ExhibitAPI.exhibit
  any D S := by
    obtain ⟨X,hx,_⟩ := Rainy.realize (rawScan D S 0) ((k S).raw _)
    exact ⟨X,hx⟩
  join {D S X Y} hx hy := by
    rcases le_total (Y.level : ℕ∞) X.level with h|h
    · exact pairScreen (k S) hx hy h
    · obtain ⟨Z,hz,a,b⟩ := pairScreen (k S) hy hx h
      exact ⟨Z,hz,b,a⟩
  raise {D S X l} hx hx' := by
    have h : (X.level : ℕ∞) ≤ (raw S l).level := by
      change _ ≤ (l : ℕ∞); exact_mod_cast hx'
    obtain ⟨Z,hz,⟨f,p⟩,e⟩ := Rainy.realize (jointScan h (rawScan D S l) X.reading.scan)
      ((k S).together h ((k S).raw _) (ScanAPI.sp hx))
    let m := f.trans (jointRight ..)
    refine ⟨Z,hz,⟨⟨_,rfl,m.needs hx 1 ?_⟩⟩,e⟩
    exact p.trans (fun _ _ _ _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
