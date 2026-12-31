module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Fog

/-!
# Enough rays testing fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space} {D : Setting R}

def Tested (M : Model O T) (p : Scan D O.reed) : Prop :=
  ∀ ⦃e f : VDivR M.param⦄,
    (∀ ⦃b : Bar R⦄ ⦃r : Ray S b⦄ ⦃d x⦄ (h : Here M p r d x), h.val e = h.val f) →
    e = f

class Clamber (S : Shape R) : Prop where
  up {A : R.Alg} [PerfectRing A R.p] {n : ℕ} (x : S.atlas n A) :
    ∃ y, (S.forget le_top).app y = x

class Quenched (R : Roster) : Prop where
  enlarge {S : Shape R} {O : Layer S} {T : Trait S} {M : Model O T}
    (a : M.param.Touch) : ∃ (b : Bar R) (x : M.space b.v.R),
      M.flexBase.app x = b.t ∧ ∃ h, VDivR.eval b.v x h = a.eval

variable [Clamber S] [ClearSky R]

lemma legible ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (p : Reading D O) (x : O.sp (CommAlgCat.of R.k K)) :
    ∃ i d, p.pick i d = x := by
  obtain ⟨y,f⟩ := Clamber.up (O.spBase.app x)
  obtain ⟨i,rfl⟩ := visible y
  exact ⟨i,p.surj i x f.symm⟩

lemma legible_bar {b : Bar R} (p : Reading D O) {x : M.space b.v.R}
    (t : M.flexBase.app x = b.t) : ∃ r : Ray S b, ∃ d, Here M p.scan r d x := by
  let := b.perf
  obtain ⟨y,f⟩ := Clamber.up (O.base.app (M.map.app x))
  obtain ⟨i,g⟩ := visible ((S.atlas ⊤).map b.red y)
  let z : O.sp b.k := ⟨O.space.map b.red (M.map.app x),
    (O.t.naturality ..).trans ((congrArg _ t).trans b.zero)⟩
  obtain ⟨d,h⟩ := p.surj i z (by
    rw [g,(S.forget _).naturality,f]
    exact O.base.naturality ..)
  exact ⟨⟨y,i,g.symm⟩,d,t,f.symm,congrArg Subtype.val h.symm⟩

lemma tested [Quenched R] (p : Reading D O)
    (g : M.param.Good) (rows : Nonempty M.param.Rows) :
    Tested M p.scan := by
  intro e f h
  obtain ⟨m⟩ := rows
  apply m.ext g
  intro i
  obtain ⟨_,_,t,_,eq⟩ := Quenched.enlarge (m.row i)
  unfold Parameter.Rows.val
  rw [← eq]
  obtain ⟨r,d,y⟩ := legible_bar p t
  exact h y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
