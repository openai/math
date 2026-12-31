module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

variable {σ τ υ : Type} [Finite σ] [Finite τ] [Finite υ]

section
variable {P : Counter S σ} {Q : Counter T τ} {U : Shape R} {W : Counter U υ}

def Pushes (m : P.Map Q) (x : P.desk.Script) (y : Q.desk.Script) :=
  ∃ (g : m.Good) (h : Q.Healthy), (g.deskHom h).script x = y

lemma Pushes.trans {m : P.Map Q} {n : Q.Map W} {x y z}
    (h : Pushes m x y) (k : Pushes n y z) : Pushes (n.comp m) x z := by
  obtain ⟨v,q,rfl⟩ := h
  obtain ⟨w,p,rfl⟩ := k
  exact ⟨w.comp v,p,by rw [← Desk.Hom.script_comp, ← w.deskHom_comp]⟩

lemma Pushes.uniq {m : P.Map Q} {x y z} (h : Pushes m x y) (k : Pushes m x z) :
    y = z := by obtain ⟨_,_,rfl⟩ := h; obtain ⟨_,_,rfl⟩ := k; rfl
end

variable {A : Ordnance S} {O O' O'' : Layer S}

structure Tray (E : A.Edition σ) (X : A.Cell O) where
  node : Node R.k
  win : Window node (E.q X)
  k : node.K
  script : (E.q X).desk.Script

variable {E : A.Edition σ} {F : A.Edition τ} {G : A.Edition υ}
  {X : A.Cell O} {Y : A.Cell O'} {Z : A.Cell O''}

abbrev Tray.rep (s : Tray E X) := s.win.gaze.kPull s.k

abbrev Tray.Pays (s : Tray E X) (n : ℕ) := s.win.Matches s.script n s.k

def Carries {k : Type} [Field k] {x y : Node k} {g : x.space ⟶ y.space}
    (m : GD.Map x.gd y.gd g) (b : y.K) (a : x.K) : Prop :=
  ∃ sub, (⟨g,m,sub⟩ : x.Map y).kPull b = a

structure Direct (p : Scan A.D O.reed) (q : Scan A.D O'.reed)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (a : X.Arrow Y)
    (s : Tray E X) (t : Tray F Y) : Prop where
  reads : a.layer.reed.Reads q p
  rep : Carries a.transplant.map s.rep t.rep
  price : Pushes ⟨f,a.transplant.fee⟩ s.script t.script

def Straight (p : Scan A.D O.reed) (q : Scan A.D O'.reed)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (s : Tray E X) (t : Tray F Y) :=
  ∃ a, Direct p q f a s t

lemma Carries.trans {k : Type} [Field k] {x y z : Node k} {g h}
    {m : GD.Map y.gd x.gd g} {n : GD.Map z.gd y.gd h}
    {a : x.K} {b : y.K} {c : z.K}
    (l : Carries m a b) (r : Carries n b c) :
    Carries (n.trans m) a c := by
  obtain ⟨i,rfl⟩ := l
  obtain ⟨j,rfl⟩ := r
  exact ⟨_, Node.Map.kPull_trans ⟨h,n,j⟩ ⟨g,m,i⟩ a⟩

lemma Straight.trans {p q r f g} {s : Tray E X} {t : Tray F Y} {u : Tray G Z}
    (l : Straight p q f s t) (h : Straight q r g t u) :
    Straight p r (g.comp f) s u := by
  obtain ⟨a,l⟩ := l
  obtain ⟨b,h⟩ := h
  refine ⟨a.trans b,h.reads.trans l.reads,?_,?_⟩
  · rw [Cell.Arrow.transplant_trans]
    exact l.rep.trans h.rep
  rw [Cell.Arrow.transplant_trans]
  exact l.price.trans h.price

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
