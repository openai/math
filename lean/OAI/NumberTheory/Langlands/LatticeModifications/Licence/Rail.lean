module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Lease
public import OAI.NumberTheory.Langlands.Elastic
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Coupled.Twin
import OAI.NumberTheory.Langlands.DG.TwNatural
/-! # Licence along literal tester inclusion -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open _root_.CategoryTheory DG

variable {ι : Type}

/-- A strict comparison of testers, preserving labels and rank.
Not required to be fully faithful. -/
structure Rail (S T : Test ι) where
  f : S.Packet ⥤ T.Packet
  [add : f.Additive]
  rank x : T.rank (f.obj x) = S.rank x
  label x : T.label (f.obj x) = S.label x
  F : Enh S.T T.T
  comm : F.comp S.q = T.q.comp (cpx.map f).enh

attribute [instance] Rail.add

namespace Rail
variable {S T : Test ι} (r : Rail S T)

theorem gen : S.gen ⋙ r.F.h = r.f ⋙ T.gen := by
  rw [Test.gen,Test.gen,Functor.assoc,← DGCat.Obj.comp_h,r.comm,
    DGCat.Obj.comp_h,Strict.enh_h,← Functor.assoc,cpx.ι_map,Functor.assoc]

variable [RoofLaw]

theorem null {x : S.Tw.Obj} (h : S.null x) :
    T.null ((cpx.map r.f).obj x) := by
  rw [T.null_iff]
  change Limits.IsZero ((T.q.comp (cpx.map r.f).enh).ob x)
  rw [← r.comm]
  exact r.F.h.map_isZero (S.null_iff.mp h)

variable [Fintype ι] {d : ι → ℕ}

def pencil {s} (p : S.Pencil d s) : T.Pencil d s where
  f := p.f ⋙ r.f
  rank x := (r.rank _).trans (p.rank x)
  label x := (r.label _).trans (p.label x)
  koszul x i _ h := by
    rw [← Functor.assoc,← Cube.map_tot]
    exact r.null (p.koszul _ _ h)


include r in
theorem axis (a : Axis d S) : Axis d T := by
  obtain ⟨s,i,j,⟨p⟩⟩ := a
  exact ⟨s,i,j,⟨r.pencil p⟩⟩

open Lab Filter Probe

omit [RoofLaw] in
private theorem high {s} (p : S.Pencil d s)
    (l : ∀ x, s.label x = x) (c : S.cone = Lab.orthant ι) :
    Tendsto p.f.obj (probeHigh d) S.high := by
  intro w y
  obtain ⟨v,h⟩ := y
  choose q hq using fun i => exists_rat_gt (v i)
  apply (eventually_ge_atTop q).mono
  intro t ht
  change p.f.obj (bundle d t) ∈ w
  apply h
  rw [p.label,l,c]
  intro i
  exact sub_pos.mpr ((hq i).trans_le (Rat.cast_le.mpr (ht i)))


variable {H : Heart} {G : Graph}
  {R : Roll G S.Packet H.C} {P : Roll G T.Packet H.C}

private theorem couple {b}
    (e : P.via r.f = R) (a : Axis d S) (c : S.cone = Lab.orthant ι)
    (v : (Studio.mk S H G R).Correct b) :
    Coupled d S T R P := by
  obtain ⟨s,l,u,⟨p⟩⟩ := a
  subst R
  let w := P.via (r.pencil p).f
  let t : w.Match w := w.matchPost (Iso.refl (𝟭 _))
  exact ⟨s,p,_,l,u,w,fun i => high p l c (v.tail i),⟨t⟩,⟨t⟩⟩

end Rail


open Lab

variable [Fintype ι] {d : ι → ℕ}
  {U : Studio ι} {m : Seal.Mode} {V : Venue (orthant ι)} {g : U.seed.Rep V.C.Obj}
  {b : ℕ}

variable [CanvasLaw]

theorem Lease.stretches
    (h : Lease U (orthant ι) b m V g)
    (a : Axis d U.test) (c : U.test.cone = orthant ι)
    {Y : Mint U.heart} (y : Y.Good 1) :
    Stretches d U.test U.seed Y.metal (U.roll.post Y.up) m V.C V.P.price g := by
  obtain ⟨v,_,i⟩ := h
  exact (v.stretches a c y m).push i.shows i.gen

theorem Lease.rail
    (h : Lease U (orthant ι) b m V g)
    (a : Axis d U.test) (c : U.test.cone = orthant ι)
    {T} (r : Rail U.test T) {P : Roll U.seed T.Packet U.heart.C}
    (e : P.via r.f = U.roll)
    {b'} (v : (Studio.mk T U.heart U.seed P).Valid (orthant ι) b') :
    Lease (Studio.mk T U.heart U.seed P) (orthant ι) b' m V g := by
  obtain ⟨w,i,j⟩ := h
  obtain ⟨k,n⟩ := (r.couple e a c w.toCorrect).symm.twin v w m
  have z := (n.post j.shows).of_iso j.gen.some
  rw [one_mul] at z
  exact ⟨v,k ≪≫ i,z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
