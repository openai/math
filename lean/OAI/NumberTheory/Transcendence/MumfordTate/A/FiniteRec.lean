module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.FiniteBottom
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Effacement
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull

/-!
# Computing finite Galois action on a cell

Search for finite zigzags using local effacement to reduce to the
bottom degree case.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Effective.FiniteGal
open Cell Refine

abbrev Zig (X : Cell (SchFT ℚ)) (n : ℤ) (m : ℕ) :=
  (Y : SCell ℚ) × (Z : SCell ℚ) ×
    ((Y.obj ⟶ X) × (Y.obj ⟶ Z) × Z.obj.HB ptC (ZMod m) n)

def Good (X : Cell (SchFT ℚ)) (d n : ℤ) (m : ℕ)
    (x : X.HB ptC (ZMod m) n) (w : Zig X n m) : Prop :=
  (∀ i, d < w.2.1.obj.deg i) ∧
    Function.Injective (pullB ptC (ZMod m) n w.2.2.1) ∧
    pullB ptC (ZMod m) n w.2.2.1 x = pullB ptC (ZMod m) n w.2.2.2.1 w.2.2.2.2

variable [AnSA] [CellAPI] [FullMapAPI] [BettiCompute]

lemma computeHB :
    Can (ECELL ℚ X, INPUT (n : ℤ) (m : ℕ), ALL [NeZero m],
      finData (X.HB ptC (ZMod m) n)) := by eff

omit [BettiCompute] in
lemma computePull :
    Can (ECELL ℚ X Y, INPUT (n : ℤ) (m : ℕ), ALL [NeZero m],
      INPUT (f : X ⟶ Y) (y : Y.HB ptC (ZMod m) n),
      getE (pullB ptC (ZMod m) n f y)) := by eff

attribute [local effect high] computeHB computePull

lemma enumZig :
    Can (ECELL ℚ X, INPUT (n : ℤ) (m : ℕ), ALL [NeZero m],
      enumerate (Zig X n m)) := by eff

lemma checkZig :
    Can (ECELL ℚ X, INPUT (d n : ℤ) (m : ℕ), ALL [NeZero m],
      INPUT (x : X.HB ptC (ZMod m) n) (w : Zig X n m), getE (Good X d n m x w)) := by
  unfold Good Function.Injective
  eff

variable [BottomEffacement] [LocalBettiEffaceable]

lemma findZig :
    Can (ECELL ℚ X, INPUT (d n : ℤ) (m : ℕ),
      ALL [NeZero m] (_ : d < n) (_ : ∀ i, d ≤ X.deg i),
      INPUT x, FIND w, Good X d n m x w) := by
  eff_intro' X d n m hd h x
  eff_search
  · obtain ⟨Y,Z,f,g,hf,hZ,z,hz⟩ :=
      BottomEffacement.efface ptC (ZMod m) X d n h
        (fun _ _ => LocalBettiEffaceable.eff _ (by omega) _) x
    obtain ⟨Y,rfl⟩ := SCell.surj Y
    obtain ⟨Z,rfl⟩ := SCell.surj Z
    exact ⟨⟨Y,Z,f,g,z⟩,hZ,(hf ptC (ZMod m) n le_rfl).injective,hz.symm⟩
  · eff_apply enumZig; all_goals eff
  · eff [checkZig]

variable [ArtinKit] [EnumQbar] [PointAPI]

lemma solveFrom :
    Can (INPUT (n : ℤ) (m : ℕ), ALL [NeZero m],
      INPUT d : ℤ, ECELL ℚ X,
      ALL _ : ∀ i, d ≤ X.deg i,
      INPUT x, modTask X n m x) := by
  eff_intro n m _
  eff_rec ih on d => (n - d).toNat
  eff_intro' X h x
  eff_cases hd : d < n
  · eff
  · eff_obtain w hw := findZig X d n m hd h x
    · eff
    · eff
    · eff
    · eff
    · eff
    eff_apply cylinder.map GQ id
      (fun σ => getE (w.2.1.obj.modTrans S S σ m n w.2.2.2.2))
    · eff_apply ih (d+1) (by omega) _ (fun i => by have := hw.1 i; omega)
      all_goals eff
    eff_intro σ _
    eff_search_eq fun y =>
      pullB ptC (ZMod m) n w.2.2.1 y = pullB ptC (ZMod m) n w.2.2.2.1
        (w.2.1.obj.modTrans S S σ m n w.2.2.2.2)
    · intro y
      rw [← modTrans_pullB lands lands (sigma_lift σ), ← hw.2.2,
        modTrans_pullB lands lands (sigma_lift σ)]
      exact hw.2.1.eq_iff
    · eff
    · eff
  · eff_apply bottom X n m (fun i => le_trans (by omega) (h i)) x
    all_goals eff

/-- Computing finite Galois action on the Betti cohomology of arbitrary
cells over ℚ. -/
class FiniteMod : Prop where
  action : Can (ECELL ℚ X, INPUT (n : ℤ) (m : ℕ), ALL [NeZero m],
    INPUT x, modTask X n m x)

theorem FiniteMod.assemblyStep : FiniteMod where
  action := by
    eff_intro' X n m x
    eff_obtain d hd : FIND d : ℤ, ∀ i, d ≤ X.deg i
    · eff_search
      · obtain ⟨d,h⟩ := (Set.finite_range X.deg).bddBelow
        exact ⟨d, fun i => h (Set.mem_range_self i)⟩
      · eff
      · eff
    eff_apply solveFrom n m d X hd x
    all_goals eff

end OAI.NumberTheory.Transcendence.Effective.FiniteGal
