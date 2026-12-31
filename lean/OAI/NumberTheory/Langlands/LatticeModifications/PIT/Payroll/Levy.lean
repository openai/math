module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Earn

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


@[instance_reducible]
def shift (x : Context M D) (r : Sheet M.N D) : Context M D :=
  ⟨x.stamp,x.pre*r⟩

variable {x : Context M D}

section

omit [Serre.Available]

lemma shifting (a : x.OK s) (hr : FreeParcel s r) (ur : x.Use s r.box.use) :
    (shift x r).OK s :=
  ⟨a.stamp,a.parcel.mul hr ur.1,
    (a.before.union ur.2).mono (a.parcel.clean.use_mul hr.clean)⟩

lemma rider (a : x.OK s) (hr : FreeParcel s r) (ur : x.Use s r.box.use)
    (hp : FreeParcel s p) (hrp : FreeParcel s (r*p)) (u : x.Use s p.box.use) :
    (shift x r).Use s p.box.use ∧ Sound s (x.sheet*r*p) := by
  have d := hr.clean.fresh hp.clean hrp.clean
  refine ⟨⟨?_,u.2⟩,_,(a.marked_mul hr ur).mul hp ?_ u.2⟩
  · filter_upwards [off_more.mpr ⟨u.1,d⟩, a.parcel.clean.use_mul hr.clean] with i h z
    exact h.mono_left z
  · filter_upwards [off_more.mpr ⟨a.fresh u,d⟩, a.marked.clean.use_mul hr.clean] with i h z
    exact h.mono_left z

omit [AddCommGroup D] in
lemma use_more {A C} : x.Use s (more A C) ↔ x.Use s A ∧ x.Use s C :=
  ⟨fun h => ⟨h.mono (.of_forall fun _ => Finset.subset_union_left),
    h.mono (.of_forall fun _ => Finset.subset_union_right)⟩, fun h => h.1.union h.2⟩
end

namespace Firm
variable (v : Firm s o h B)
include v

lemma levy (up : ClearSky s o h) (hp : FreeParcel s p) (hq : FreeParcel s q)
    (hr : FreeParcel s r) (hrp : FreeParcel s (r*p)) (hrq : FreeParcel s (r*q))
    (w : Earn s o h p q k f) :
    Earn s o h (r*p) (r*q) k (f.wl r.box) := by
  intro n
  have nz : ¬f.Same s.U 0 := fun z => n (by simpa using z.wl r.box)

  refine up _ hrp hrq (hr.usage.union (hp.usage.union hq.usage)) ?_
  intro x a b c d
  obtain ⟨ur,d⟩ := use_more.mp d
  obtain ⟨l,m⟩ := use_more.mp d
  have b' := shifting a hr ur
  obtain ⟨l',t⟩ := rider a hr ur hp hrp l
  obtain ⟨m',u⟩ := rider a hr ur hq hrq m
  have W := w nz (shift x r) b' l' m'
  have U := v.reroute t u (dressed hp b' l') (dressed hq b' m')
    (Rib.assoc _ _ _) (add_assoc ..) W
  exact (v.bend t u (dressed hrp a b) (dressed hrq a c)).mp U

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
