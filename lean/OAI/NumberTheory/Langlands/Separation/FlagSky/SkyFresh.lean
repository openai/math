module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.Family.SkyCov
import OAI.NumberTheory.Langlands.Separation.Absorb
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Extra slots as spectators; fresh family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open scoped _root_.Topology NNReal ENNReal

open Score

variable {A : ℕ → Stage} {X : Obj A}

def diagArrow (X : Obj A) (n : ℕ) : Arrow X (X.slot n) where
  hom _ := copies.rankHom _ _

def diagCut (x : X.Lat) (n : ℕ) := (diagArrow X n).lift x

@[simp] theorem rk_diagCut (x : X.Lat) (n) : rk (diagCut x n) = rk x := by
  simp [diagCut]

def bendArrow (X : Obj A) (k n : ℕ) : Arrow (X.slot (k+n)) ((X.slot k).slot n) where
  hom _ := (copies.packProd _ ((wordsAdd _ _ _).trans (Equiv.prodComm ..))).symm.rankHom

variable {n m : ℕ} (k : ℕ)

def bend (F : Flag X (k+n)) : Flag (X.slot k) n :=
  (bendArrow X k n).lift.mapScore F

private theorem Strong.bend {F : Flag X (k+n)} {f : WSeq X (k+n)} (h : Strong f F) :
    Strong (fun i => absorb k (f i)) (FlagSky.bend k F) :=
  h.arrow (bendArrow X k n)

def extra (F : Flag X n) : Flag (X.slot k) n :=
  bend k (up (Fin.natAddEmb k) F)

set_option backward.isDefEq.respectTransparency.types false in
theorem up_extra {F : Flag X n} (h : F.L2) (e : Fin n ↪ Fin m) :
    up e (extra k F) = extra k (up e F) := by
  obtain ⟨f,p,_⟩ := strong_some h
  have l := (((p.up_slots (Fin.natAddEmb k)).bend k).up_slots (X := X.slot k) e).pass.has
  have r := (((p.up_slots e).up_slots (Fin.natAddEmb k)).bend k).pass.has
  refine l.unique ?_
  unfold extra
  convert r using 1
  funext i
  erw [place_absorb, ← place_trans, natAdd_addEmb, place_trans]

set_option backward.isDefEq.respectTransparency.types false in
theorem bend_front {F : Flag X k} (h : F.L2) (n : ℕ) :
    bend k (up (Fin.castAddEmb n) F) =
      (diagArrow _ n).lift.mapScore F := by
  obtain ⟨f,p,_⟩ := strong_some h
  have l := ((p.up_slots (Fin.castAddEmb n)).bend k).pass.has
  simp_rw [absorb_front] at l
  exact l.unique (p.arrow (diagArrow _ n)).pass.has

theorem fixed_extra {F : Flag X n} (h : F.L2) {g : ∀ i, Gate (A i).L n}
    (he : act g F = F) : act g (extra k F) = extra k F := by
  obtain ⟨f,p,_⟩ := strong_some h
  have q := (p.up_slots (Fin.natAddEmb k)).bend k
  refine (q.pass.eq (q.gates g).pass fun ε hε => ?_).symm
  have t := p.d2 (p.gates g)
  rw [he, d2_self] at t
  filter_upwards [t.eventually_le_const hε] with i hi
  change Score.moved2 _ _ ≤ ε
  erw [moved2_absorb, place, ArrayLens.moved2_flag]
  exact hi

namespace Family

variable (P : Family X)

def fresh (P : Family X) (k : ℕ) : Family (X.slot k) where
  flag n := extra k (P.flag n)
  lp n := (P.lp_right k n).mapScore _
  growth := by simpa [extra, bend] using P.growth
  fixed n _ hg := fixed_extra k (P.lp n) (P.fixed n _ hg)
  add n m := by
    rw [up_extra k (P.lp n), up_extra k (P.lp m), ← P.add n m]
    simp [extra, up_add, bend, RankHom.mapScore_add]

@[simp] theorem law_fresh (n) : ((P.fresh k).flag n).law = (P.flag n).law := by
  simp [fresh, extra, bend]

theorem zero_fresh (t) (n) :
    ((P.fresh k).flag n).pair (.ind (diagCut ((P.flag k).ge t) n)) = 0 := by
  change (bend k (P.right k n)).pair _ = _
  have e := bend_front k (Score2.ind ((P.flag k).ge t)).l2 n
  -- Coerce L2 to flag
  change bend k (up _ (.ind _)) = RankHom.mapScore _ (.ind _) at e
  have ee : bend k (up (Fin.castAddEmb n) (.ind ((P.flag k).ge t))) =
      ind (diagCut ((P.flag k).ge t) n) := by rw [e]; simp [diagCut]
  rw [← ee]
  simpa [bend, external] using P.fresh_cut k n t

theorem rk_fresh (t) (n) (s) :
    rk (diagCut ((P.flag k).ge t) n ⊓ ((P.fresh k).flag n).ge s) =
      rk ((P.left k n).ge t ⊓ (P.right k n).ge s) := by
  have e : diagCut ((P.flag k).ge t) n = (bend k (P.left k n)).ge t := by
    rw [left, bend_front k (P.lp _)]
    rfl
  rw [e]
  change rk ((bend k (P.left k n)).ge t ⊓ (bend k (P.right k n)).ge s) = _
  simp [bend, ← map_inf]

end Family

end OAI.NumberTheory.Langlands.Separation.FlagSky
