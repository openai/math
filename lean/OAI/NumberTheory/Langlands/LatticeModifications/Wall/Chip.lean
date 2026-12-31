module

public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.ReedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect
public import OAI.NumberTheory.Langlands.AG.Branch.Defs

/-!
# Label chips

Highlight branches over the finite atlas according to a color on labels.
Characterized by a lightweight test over full marked badges.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape AG _root_.CategoryTheory MulOpposite

variable {R : Roster} {S : Shape R} {l : ℕ}
  {Z : Space R.k} {f : Z ⟶ S.atlas l}
  {P : (S.gd l).Action f} {U : Subgroup R.JAll} {D : Setting R} {α : Type}

def Coded (U : Subgroup R.JAll) (c : D.Stone → α) : Prop :=
  IsLocallyConstant c ∧ ∀ j ∈ U, ∀ d, c (op j • d) = c d

namespace Detect
variable (e : Detect P U)

def Near : Set R.JAll :=
  { j | ∃ (A : R.Alg) (_ : PerfectRing A R.p), IsField A ∧
    ∃ (b : Badge S A) (z z' : Z A), e.rel b z ∧ e.rel (j • b) z' }

def Solo (c : D.Stone → Option α) : Prop :=
  ∀ j ∈ e.Near, ∀ d, c d ≠ none → c (op j • d) ≠ none → j ∈ U

def Dye (c : D.Stone → α) (p : Scan D (Reed.colors P α)) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p], IsField A → ∀ b z, e.rel b z →
    ∀ d h t, (colors.read (p.pick b.inspector d)).color (𝟙 A) z h t = c d

def Spot (c : D.Stone → Option α) (p : Scan D (Reed.palette P α)) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p], IsField A → ∀ b z, e.rel b z →
    ∀ d h t, (palette.read (p.pick b.inspector d)).color (𝟙 A) z h t = c d

def Prox (s : Set Z.Pt) : Set R.JAll :=
  { j | ∃ (A : R.Alg) (_ : PerfectRing A R.p), IsField A ∧
    ∃ (b : Badge S A) (z z' : Z A), e.rel b z ∧ e.rel (j • b) z' ∧
      ∃ t, Space.point z t ∈ s ∧ Space.point z' t ∈ s }

lemma prox_subset_near (s : Set Z.Pt) : e.Prox s ⊆ e.Near := by
  rintro j ⟨A, h, hf, b, z, z', r, r', -⟩
  exact ⟨A,h,hf,b,z,z',r,r'⟩

def Apart (s : Set Z.Pt) (c : D.Stone → Option α) : Prop :=
  ∀ j ∈ e.Prox s, ∀ d, c d ≠ none → c (op j • d) ≠ none → j ∈ U

open Classical in
def Glow (s : Set Z.Pt) (c : D.Stone → Option α) (p : Scan D (Reed.palette P α)) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p], IsField A → ∀ b z, e.rel b z →
    ∀ d h t, (palette.read (p.pick b.inspector d)).color (𝟙 A) z h t =
      if Space.point z t ∈ s then c d else none

lemma apart_of_solo {c : D.Stone → Option α} (hc : e.Solo c) (s) : e.Apart s c :=
  fun j hj => hc j (e.prox_subset_near s hj)

lemma glow_univ (c : D.Stone → Option α) (p) :
    e.Glow Set.univ c p ↔ e.Spot c p := by
  simp only [Glow, Spot, Set.mem_univ, ↓reduceIte]

structure Law : Prop where
  glow {D : Setting R} {α : Type} {s : Set Z.Pt} {c : D.Stone → Option α} :
    IsClopen s → P.gd.Stable s → Coded U c → e.Apart s c → ∃! p, e.Glow s c p
  dye {D : Setting R} {α : Type} {c : D.Stone → α} :
    Coded U c → ∃! p, e.Dye c p

lemma Law.spot {e : Detect P U} (l : e.Law) {c : D.Stone → Option α}
    (h : Coded U c) (hc : e.Solo c) : ∃! p, e.Spot c p := by
  simp_rw [← e.glow_univ]
  exact l.glow isClopen_univ (by simp) h (e.apart_of_solo hc _)

end Detect

structure ClearGlass (P : (S.gd l).Action f) : Prop where
  colorable : Colorable f
  colors (α : Type) [Finite α] : (Reed.colors P α).Valid
  palette (α : Type) [Finite α] : (Reed.palette P α).Valid
  law {U : _} (e : Detect P U) : e.Law

class ColorAPI (R : Roster) : Prop where
  clear {S : Shape R} {l : ℕ} {Z : Space R.k} {f : Z ⟶ S.atlas l} :
    Branch f → ∀ P : (S.gd l).Action f, ClearGlass P

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

