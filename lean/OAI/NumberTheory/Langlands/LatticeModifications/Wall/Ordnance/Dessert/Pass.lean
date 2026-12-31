module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Tray
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Boards

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp Canal

variable {A : Ordnance S} {B : Ordnance T}
  {L : Layer S} {M : Model L A.T} {U : Space R.k} {src : U ⟶ M.space} {n : ℕ}
  {O : Layer T} {O' : Layer S}
  {X : (mate A B).Cell O} {Y : A.Cell O'}
  {σ τ : Type} [Finite σ] [Finite τ]
  {E : (mate A B).Edition σ} {F : A.Edition τ}

variable {V : Space R.k} {v : V ⟶ Y.M.space}

structure Ferry (P : Arch M (.plain T n) B.T src) (dot : Bows S T) (c : Current S T)
    (p : Scan A.D O.reed) (q : Scan A.D O'.reed)
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))
    (Q : Portico Y.M X.M v) (s : Tray E X) (t : Tray F Y) : Prop where
  ok : F.ok Y
  level : n = O.level
  reflects : ∃ u, Q.Reflects (level ▸ P) u
  bows ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (a : Y.M.port v (CommAlgCat.of R.k K)) (i j d) :
    Meets dot i j →
    Y.M.special.map.app ((Y.M.gate v).app a) = q.pick i d →
    faces X.M (Q.sp.app a) j →
    Q.top.app a = p.pick j d
  traces : Traces Y.M X.M q p c.link Q.fee
  rep : Carries Q.spMap s.rep ((t.win.view.fromRestrict (Y.M.gate v)).kPull t.rep)
  price : Pushes ⟨g,Q.fee⟩ s.script t.script

variable (P : Arch M (.plain T n) B.T src) (dot : Bows S T) (c : Current S T)
    (p : Scan A.D O.reed) (q : Scan A.D O'.reed)
    (g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ))

def Out (s : Tray E X) (t : Tray F Y) :=
  ∃ O₁, ∃ X₁ : (mate A B).Cell O₁, ∃ s₁ : Tray E X₁, ∃ p₁,
    Straight p p₁ .id s s₁ ∧
    ∃ V, ∃ v : V ⟶ Y.M.space, ∃ Q : Portico Y.M X₁.M v,
      Ferry P dot c p₁ q g Q s₁ t

def Across (s : Tray E X) (t : Tray F Y) :=
  ∃ O₂, ∃ Y₂ : A.Cell O₂, ∃ t₂ : Tray F Y₂, ∃ q₂,
    Out P dot c p q₂ g s t₂ ∧ Straight q₂ q .id t₂ t

variable {P dot c p q g}

lemma Across.next {O''} {Z : A.Cell O''} {r} {s : Tray E X} {t : Tray F Y} {u : Tray F Z}
    (h : Across P dot c p q g s t) (k : Straight q r .id t u) :
    Across P dot c p r g s u :=
  let ⟨_,_,_,_,o,l⟩ := h
  ⟨_,_,_,_,o,l.trans k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
