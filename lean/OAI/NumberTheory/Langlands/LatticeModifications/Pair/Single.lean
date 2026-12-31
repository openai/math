module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Scope
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Aspect
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# The linear uniqueness estimate
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Single

open Gauge DG _root_.CategoryTheory Filter
open scoped Ac

variable {s : Format} {a b : ℝ}

structure Setup (s : Format) (a b : ℝ) where
  C : DGCat.{0}
  [stable : Stable C]
  E : Ac.{0}
  [abel : Abel E]
  [measured : Measured E]
  P : Price C.triCat
  R : Screen s C.triCat E
  projects : R.Projects P
  e : ℝ
  nonneg : 0 ≤ e
  X : C.triCat
  Y : C.triCat
  Z : C.triCat
  f : X ⟶ Y
  r : X ⟶ Z
  xpos : R.ClosePos (C.triCat.pack X) e
  ypos : R.ClosePos (C.triCat.pack Y) e
  zpos : R.ClosePos (C.triCat.pack Z) e
  x : P.Icc a b X
  y : P.Icc a b Y
  z : P.Icc a b Z
  fe (l) : len E ((R.view l).onTri f).range.quot ≤ e
  re (l) : len E ((R.view l).onTri r).range.quot ≤ e
  ker (l) : (len E).sbDist ((R.view l).onTri f).ker ((R.view l).onTri r).ker ≤ e
  χ : C.triCat → ℝ
  charge : IsCharge χ
  bound (W) : |χ W| ≤ P.mass W

attribute [instance] Setup.stable Setup.abel Setup.measured

def error (t : Setup s a b) : ℝ := |t.χ t.Y - t.χ t.Z|


variable [Serre.Available.{0}] [ScopeAPI] [BUP.Law]

lemma gauge (g : Gauge ℕ) (t : ℕ → Setup s a b) (zero : g.bar (fun i => (t i).e) = 0) :
    g.bar (fun i => error (t i)) ≤ 0 := by
  let P i := (t i).P
  obtain ⟨S,h⟩ := ScopeAPI.scope g P _ (fun i => (t i).projects)
  have raw {x} (hx : ∀ i, (P i).Icc a b (x i)) : Band g P x :=
    ⟨a-1,b,.of_forall fun i => ⟨(hx i).1 (by linarith), (hx i).2⟩⟩
  let X : g.Air P := ⟨_,raw fun i => (t i).x⟩
  let Y : g.Air P := ⟨_,raw fun i => (t i).y⟩
  let Z : g.Air P := ⟨_,raw fun i => (t i).z⟩
  have pos (W : g.Air P) (p : ∀ i, (t i).R.ClosePos ((t i).C.triCat.pack (W.1 i)) (t i).e) :
      S.screen.Pos W.z :=
    (S.pos_iff W).mpr fun l j n =>
      g.squeeze (fun i => (len _).nonneg _) (fun i => p i l j n) zero
  have px := pos X (fun i => (t i).xpos)
  have ff l := (S.compare l).aspect X Y (fun i => (t i).f)
  have rr l := (S.compare l).aspect X Z (fun i => (t i).r)
  let f := (g.world P).packMor (X.map Y fun i => (t i).f)
  let r := (g.world P).packMor (X.map Z fun i => (t i).r)
  have fe : S.screen.grid.Epi f :=
    ⟨px,pos Y (fun i => (t i).ypos),fun l => (ff l).epic.mpr
      (g.squeeze (fun i => (len _).nonneg _) (fun i => (t i).fe l) zero)⟩
  have re : S.screen.grid.Epi r :=
    ⟨px,pos Z (fun i => (t i).zpos),fun l => (rr l).epic.mpr
      (g.squeeze (fun i => (len _).nonneg _) (fun i => (t i).re l) zero)⟩
  obtain ⟨j,_⟩ := h.sees.good.epi_iso fe re (fun l => ((ff l).ker_eq (rr l)).mpr
    (g.squeeze (fun i => (len _).sbDist_nonneg ..) (fun i => (t i).ker l) zero))
  have b : Bound P (fun i => (t i).χ) 1 :=
    ⟨fun i => (t i).charge, fun i W => by rw [one_mul]; exact (t i).bound W⟩
  unfold error
  rw [bar_abs,bar_sub, ← (g.clear P).reads b Y (show Y.z ≅ Z.z from j.untri),
    ← Z.value b,sub_self,abs_zero]

public theorem unique (s : Format) (a b : ℝ) :
    ∃ M, 0 ≤ M ∧ UniqueEstimate s a b M := by
  obtain ⟨M,h,k⟩ := ((eventually_ge_atTop 0).and
    (ratio Setup.e error Setup.nonneg (gauge (s := s) (a := a) (b := b)))).exists
  refine ⟨M,h,?_⟩
  intro D E _ _ P R p
  obtain ⟨C,_,rfl⟩ := p.enhanced
  intro e v X Y Z f r x y z hx hy hz fe re ker χ c b
  exact k ⟨C,E,P,R,p,e,v,_,_,_,f,r,x,y,z,hx,hy,hz,fe,re,ker,χ,c,b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Single
