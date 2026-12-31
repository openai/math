module

public import OAI.RepresentationTheory.Langlands.SCusp.Opposition.CornerAvg

/-!
# Split step in opposition

For a cut `e,f`, write `U=eRf,L=fRe`. Suppose that a vector
is fixed by `L` but annihilated on averaging over `U`. (Here
rectangles act via the corresponding unipotents.) If we split
`e=p+q` and know the opposition assertion in smaller size,
we deduce that the vector is annihilated on averaging over
`H=pRq`. Indeed if the averaged vector were nonzero, we could
average it successively over the two subrectangles of `U` and
still get a nonzero vector, using the `H`-invariance.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Opposition

open Module

variable {R V : Type} [Ring R] [AddCommGroup V] [Module ℂ V]
variable {e f p q x y z : R} (π : Rˣ →* End ℂ V)

lemma act_orth (hx : x*x=0) (hy : y*y=0) (ho : x*y=0) (ho' : y*x=0) (v) :
    act π x (act π y v) = act π y (act π x v) := by
  rw [act_comm π hx hy ho', ho, act_zero]; rfl

variable [Finite R]

/-- Opposition injectivity at a cut. -/
def Inject (e f : R) : Prop :=
  ∀ v, Holds π f e v → avg π e f v = 0 → v = 0

namespace Split

variable {π} {v : V}

lemma hold_avg (h : Split e f p q) (hv : Holds π f e v) :
    Holds π f e (avg π p q v) := by
  intro x hx
  rw [avg_sum, map_sum]
  exact Finset.sum_congr rfl fun y _ => by
    have hy := in_rect y
    rw [act_comm π (hx.sq h.cut.swap) (hy.sq h.inner) (hy.orth hx h.qf.ef),
      hv ((hx.mul hy).right h.right), hv hx]

lemma killed_avg (h : Split e f p q) (hz : avg π e f v = 0) :
    avg π e f (avg π p q v) = 0 := by
  rw [avg_sum π p q, map_sum]
  refine Finset.sum_eq_zero fun x _ =>
    zero_factor (avg π e f * act π x) (e := e) (f := f) (π := π) ?_ (by rw [hz,map_zero])
  intro y hy
  have hx := in_rect x
  have hxy := hx.mul hy
  rw [End.mul_apply, act_comm π (hx.sq h.inner) (hy.sq h.cut) (hy.orth hx h.pf.fe),
    h.cut.avg_act _ hy, act_orth π (hx.sq h.inner) (hxy.sq h.pf)
      (hx.orth hxy h.inner.fe) (hxy.orth hx h.pf.fe),
    h.cut.avg_act _ (hxy.left h.left)]
  rfl

lemma killed_twice (h : Split e f p q) (hz : avg π e f v = 0) :
    avg π q f (avg π p f v) = 0 := by
  refine zero_factor (avg π q f * avg π p f) (e := e) (f := f) (π := π) ?_ (by rw [hz,map_zero])
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := h.decomp hx
  have he : avg π p f (act π b v) = act π b (avg π p f v) := by
    rw [avg_sum, avg_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ =>
      act_orth π ((in_rect a).sq h.pf) (hb.sq h.qf)
        ((in_rect a).orth hb h.qf.fe) (hb.orth (in_rect a) h.pf.fe) v
  rw [End.mul_apply, h.cut.act_add π (ha.left h.left) (hb.left h.right), h.pf.avg_act _ ha, he,
    h.qf.avg_act _ hb]
  rfl

lemma hold_second (h : Split e f p q) (hv : Holds π f e v) (hh : Holds π p q v) :
    Holds π f q (avg π p f v) := by
  intro y hy
  rw [avg_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := in_rect x
  have := act_comm π (hx.sq h.pf) (hy.sq h.qf.swap) (hy.orth hx h.inner.fe) v
  rw [hh (hx.mul hy), hv (hy.right h.right)] at this
  exact this.symm

lemma split_killed (h : Split e f p q) (hp : Inject π p f) (hq : Inject π q f)
    (hv : Holds π f e v) (hz : avg π e f v = 0) :
    avg π p q v = 0 :=
  hp _ (fun _ hx => h.hold_avg hv (hx.right h.left))
    (hq _ (h.hold_second (h.hold_avg hv) (h.inner.holds_avg _ _))
      (h.killed_twice (h.killed_avg hz)))

end Split
end OAI.RepresentationTheory.Langlands.SCusp.Opposition
