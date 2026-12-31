module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

variable {P : Layer S} {N : Model P T} {v : EStamp N.gd} (a : M.Map N)
lemma over_app (x : M.space A) :
    N.map.app (a.map.app x) = a.layer.map.app (M.map.app x) :=
  congrArg (fun f : M.space ⟶ P.space => f.app x) a.over

lemma Sound.down {y} (h : Sound M x y) : Sound N (a.map.app x) y := by
  rw [Sound, comp_app, over_app, a.layer.base]
  rw [Sound, comp_app] at h
  rw [←h, S.forget_forget]


lemma along_map (unit : a.layer.e = 1) : Clip.Along M.param N.param a.map := by
  intro A x
  change core.proj R.p A (P.t.app (N.map.app (a.map.app x))) = _
  erw [over_app, a.layer.t, unit, R.ram_one]
  rfl

lemma Medium.receive (unit : a.layer.e = 1) (m : Medium c N v k)
    (le : v.ideal.pull a.map ≤ u.ideal) :
    Medium c M u k where
  pos := m.pos
  solid := m.solid
  high := m.high.trans (by exact_mod_cast a.layer.le)
  cap := by
    intro A x
    rw [←along_map a unit x]
    exact le x (m.cap _)
  clear x d hr y hy := by
    rw [frequency, ←along_map a unit x]
    exact m.clear _ d ((le x).trans hr) y (hy.down a)

lemma Medium.weaken {v : EStamp M.gd} (m : Medium c M u k) (le : u.ideal ≤ v.ideal) :
    Medium c M v k :=
  m.receive (.refl M) rfl le

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
