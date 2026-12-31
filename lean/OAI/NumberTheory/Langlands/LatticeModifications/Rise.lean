module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

/-!
# Shape family before slot labels

`Rise` picks which paired slots to view and abstracts away year labels.
Its `shape`, `scene` agree definitionally with `Viewlet`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

@[ext]
structure Rise (l : S.Scope p) (I : Type) where
  y : I → S.QuakeShape
  neutral (i d) : Neutral l.perm ((y i).profile d).word

namespace Rise

variable {l : S.Scope p} {I : Type} (g : Rise l I)

/-- Static panel coordinates: (slot, leg name or auxiliary name). -/
abbrev Panel (_g : Rise l I) := I × S.clock.Panel

/-- Static tags; the same in either order. -/
abbrev Tags (_g : Rise l I) := I → S.clock.Panel → StringTag p

abbrev quake (z : g.Tags) (i : I) : l.Quake := ⟨g.y i, z i⟩

abbrev Sites (z : g.Tags) := (i : I) → (g.quake z i).Pair

def Ordinary : Prop := ∀ i, (g.y i).Ordinary

/-- Left chamber side. -/
abbrev base (_g : Rise l I) : I → Bool := fun _ => false

abbrev single (y : S.QuakeShape) (h : ∀ d, Neutral l.perm (y.profile d).word) :
    Rise l Unit :=
  ⟨fun _ => y, fun _ => h⟩

variable [Fintype I] [DecidableEq I] (s : I → Bool)

abbrev shape : Shape (l.roster I) where
  profile i := (g.y i).profile (s i)
  neutral i := g.neutral i (s i)

abbrev arr (i : I) := (g.y i).arr (s i)

def panel : (g.shape s).Panel ≃ g.Panel where
  toFun j := (j.1, (g.arr s j.1).panelEquiv j.2)
  invFun j := ⟨j.1, (g.arr s j.1).panelEquiv.symm j.2⟩
  left_inv j := by dsimp; rw [Equiv.symm_apply_apply]
  right_inv j := by dsimp; rw [Equiv.apply_symm_apply]

theorem panel_fst (j) : (g.panel s j).1 = j.1 := rfl

theorem panel_snd (j) : (g.panel s j).2 = (g.arr s j.1).panelEquiv j.2 := rfl

abbrev scene (z : g.Tags) : Scene (g.shape s) l.field where
  tag j := z (g.panel s j).1 (g.panel s j).2

variable {g} {z : g.Tags}

abbrev strings (x : g.Sites z) : (g.scene s z).Strings :=
  fun i => (x i).string (s i)

abbrev label (x : g.Sites z) : (l.setting I).D := fun i => (x i).label

variable (g)

theorem panelDim (j : (g.shape s).Panel) :
    ((g.shape s).profile j.1).panelDim j.2 = S.clock.dim (g.panel s j).2 :=
  (g.arr s j.1).panelDim_eq _

theorem dim : (g.shape s).dim = S.clock.totalDim * Fintype.card I := by
  unfold Shape.dim
  calc
    _ = ∑ _i : I, S.clock.totalDim :=
      Finset.sum_congr rfl (fun i _ => (g.arr s i).totalDim_eq)
    _ = _ := by simp [Nat.mul_comm]

theorem rankOne : (g.shape s).RankOne := by
  intro i e he
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
  change (((g.arr s i).profile.word.get j).rank = 1)
  rw [(g.arr s i).word_get]
  exact (g.arr s i).rank_one _

end Rise

end OAI.NumberTheory.Langlands.LatticeModifications
