module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Fork
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MatchCarry
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRecord

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

variable {σ : Type} {A : Ordnance S} {E : A.Edition σ} {O O' : Layer S}
  {X : A.Cell O} {Y : A.Cell O'}
  {N : Node R.k}

open Counter
variable [Finite σ] {p : Scan A.D O.reed} {q : Scan A.D O'.reed}

abbrev refineTo (E : A.Edition σ) (a : X.Arrow Y) : (E.q X).Refine (E.q Y) :=
  a.transplant

variable {a : X.Arrow Y}
  (n : (refineTo E a).Nice)
  (g : (refineTo E a).toMap.Good)
  (h : (E.q Y).Healthy)
  (r : a.layer.reed.Reads q p)
  {w : Window N (E.q X)} {j : ℕ} {x y : (E.q X).desk.Script} {k l : N.K}

include n r in
lemma send {N'} {w' : Window N' (E.q Y)} {u : N'.Map N}
    (m : w.Along w' u (refineTo E a)) (e : w.Matches x j k) :
    Straight p q .id (⟨_,w,k,x⟩ : Tray E X)
      (⟨_,w',u.kPull k,(g.deskHom h).script x⟩ : Tray E Y) ∧
    w'.Matches ((g.deskHom h).script x) j (u.kPull k) :=
  ⟨⟨a,r,⟨_,m.kPull_eq k⟩,g,h,rfl⟩,e.along m n g h⟩

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

def Glazed (w : Window N (E.q X)) (j : ℕ) (x y : (E.q X).desk.Script) (k l : N.K) :=
  ∃ P, (E.q X).desk.Blend x y 1 ((E.q X).desk.whole P) ∧
    w.Filling j (w.gaze.kPull (k-l)) P

include n in
private lemma fill [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k]
    [WK.StackAPI R.k]
    {c P} (e : w.Filling j c P) :
    (reach w a).Filling j ((link w a).kPull c) ((g.deskHom h).poly P) := by
  obtain ⟨v,t,p,b,m⟩ := e.serves
  refine ⟨(g.deskHom h).vertical e.vertical, _, total w a t, ?_, ?_, ?_⟩
  · rw [← map_sub, ← (link w a).pull_charge, ← Node.Map.pull_part, p,map_zero]
  · rw [← map_sub]
    exact b.pull _
  · refine ((m.pull (link w a)).remap (refineTo E a).toMap.vec _ (fun z => ?_)
      (hom_exp (g.deskHom h) j))
    change (E.q Y).H _ = EPicR.pull (refineTo E a).map ((E.q X).H _)
    rw [(refineTo E a).toMap.H_vec h, Refine.wd,n.hor,H_apply,map_sub,← n.cl]
    rfl

include n in
lemma Glazed.send [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k]
    [WK.StackAPI R.k] (e : Glazed w j x y k l) :
    Glazed (reach w a) j ((g.deskHom h).script x) ((g.deskHom h).script y) k l := by
  obtain ⟨P,b,f⟩ := e
  have m : w.Along (reach w a) (.refl _) (refineTo E a) := ⟨.ofEq rfl rfl⟩
  refine ⟨_,(g.deskHom h).correct b,?_⟩
  have j' := m.kPull_eq (k - l)
  rw [Node.Map.kPull_refl] at j'
  rw [← j']
  exact fill n g h f

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
