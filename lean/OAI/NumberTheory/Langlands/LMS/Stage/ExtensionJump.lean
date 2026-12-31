module

public import OAI.NumberTheory.Langlands.LMS.Data
public import OAI.NumberTheory.Langlands.RegMul
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Calculus of jumps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN

variable {V : Type} {n : V → ℝ}
  {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : Stage C n} {T : Stage D n}
  {E : Ac.{0}} [Tensor E] [Rows E] {U : Stage E n}

namespace Jump

variable (j : Jump S T) (p : RefSite V) {A : Row C}

theorem norm {x : S.sys p A} (hx : (S.sys p).Centered x) :
    dist (j.map p x) 0 = dist x 0 := by
  rw [← j.map_zero p A]
  exact j.dist_map p hx ((S.sys p).centered_zero A)

theorem pairing_map {x y : S.sys p A} (hx : (S.sys p).Centered x)
    (hy : (S.sys p).Centered y) :
    pairing (j.map p x) (j.map p y) = pairing x y := by
  rw [pairing, j.norm p hx, j.norm p hy, j.dist_map p hx hy, pairing]

theorem map_dilate {x : S.G A} (hx : S.G.Centered x) (t : ℝ) :
    j.map .gen (dilate t x) = dilate t (j.map .gen x) := by
  rw [← dilate_clamp t, ← dilate_clamp t (j.map .gen x)]
  have ht := le_max_right t 0
  refine IsRadialPoint.eq ⟨?_, ?_⟩ ht
  · rw [j.norm .gen (hx.dilate _), j.norm .gen hx, dist_dilate_zero _ ht]
  · rw [j.dist_map .gen (hx.dilate _) hx, j.norm .gen hx, dist_dilate_self _ ht]

theorem J_map {x : S.G A} {y : S.sys p A}
    (hx : S.G.Centered x) (hy : (S.sys p).Centered y) :
    T.J p (j.map .gen x) (j.map p y) = S.J p x y := by
  let r := (S.sun p).sunMap A
  let q := (T.sun p).sunMap (j.reg.row A)
  refine tendsto_nhds_unique (q.tendsto_J _ _) ((r.tendsto_J x y).congr ?_)
  intro t
  change pairing (S.sun p (dilate t x)) y / t =
    pairing (T.sun p (dilate t (j.map .gen x))) (j.map p y) / t
  rw [← j.map_dilate hx, ← j.map_sun p (hx.dilate _),
    j.pairing_map p (((S.sun p).centered_iff _).mpr (hx.dilate _)) hy]

theorem h_le {x : S.G A} (hx : S.G.Centered x) :
    T.ht.h (j.map .gen x) ≤ S.ht.h x :=
  EReal.neg_le_neg_iff.mpr (j.d_le hx)

theorem map_regMul {G : SG} (F : SGFun G (Row.core C))
    {a b : G} {x : S.sys p (F.row a)} {y : S.sys p (F.row b)}
    (hx : (S.sys p).Centered x) (hy : (S.sys p).Centered y) :
    j.map p ((S.sys p).regMul F x y) =
      (T.sys p).regMul (F.seq j.reg) (j.map p x) (j.map p y) := by
  rw [regMul, j.map_act p _ (hx.mul hy), j.map_mul p hx hy,
    ← (T.sys p).act_trans]
  rfl

@[instance_reducible]
def trans (k : Jump T U) : Jump S U where
  reg := j.reg.seq k.reg
  map p _ x := k.map p (j.map p x)
  centered p _ _ hx := k.centered p (j.centered p hx)
  map_zero p A := by rw [j.map_zero, k.map_zero]
  dist_map p _ _ _ hx hy := (k.dist_map p (j.centered p hx) (j.centered p hy)).trans
    (j.dist_map p hx hy)
  map_act p _ _ e _ hx := by
    rw [j.map_act p _ hx, k.map_act p _ (j.centered p hx)]
    rfl
  map_mul p _ _ _ _ hx hy := by
    rw [j.map_mul p hx hy]
    exact k.map_regMul p j.reg (j.centered p hx) (j.centered p hy)
  map_sun p _ _ hx := by rw [j.map_sun p hx, k.map_sun p (j.centered .gen hx)]
  d_le hx := (j.d_le hx).trans (k.d_le (j.centered .gen hx))

theorem Admissible.trans {j : Jump S T} {k : Jump T U}
    (hj : j.Admissible) (hk : k.Admissible) : (j.trans k).Admissible where
  preserves v := (hj.preserves v).trans (hk.preserves v)
  fits p _ _ hx _ h := hk.fits p (j.centered p hx) (hj.fits p hx h)

@[instance_reducible]
def refl (S : Stage C n) : Jump S S where
  reg := .id _
  map _ _ x := x
  centered _ _ _ h := h
  map_zero _ _ := rfl
  dist_map _ _ _ _ _ _ := rfl
  map_act _ _ _ _ _ _ := rfl
  map_mul p _ _ _ _ _ _ := ((S.sys p).act_refl _).symm
  map_sun _ _ _ _ := rfl
  d_le _ := le_rfl

theorem admissible_refl (S : Stage C n) : (refl S).Admissible where
  preserves _ := Rack.Preserves.id _
  fits _ _ _ _ _ h := h

end Jump

@[instance_reducible]
def Candidate.extend (k : Candidate S) (j : Jump k.T U) (h : j.Admissible) :
    Candidate S where
  D := E
  T := U
  j := k.j.trans j
  adm := k.adm.trans h

theorem candidate_nonempty (S : Stage C n) : Nonempty (Candidate S) :=
  ⟨{ D := C, T := S, j := .refl S, adm := Jump.admissible_refl S }⟩

end OAI.NumberTheory.Langlands.LMS.Stage
