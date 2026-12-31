module

public import OAI.NumberTheory.Langlands.LatticeModifications.TwistHigh
public import OAI.NumberTheory.Langlands.ViewLift
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.Gr.Rep
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.LatticeModifications.Affine

/-! # Views yield universal windows -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.View
open AG Space Gr

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}

def projectPB {S U B : Space k} (u : U ⟶ B) (j : S ⟶ B) :
    pb (u.perfection p) (j.perfection p) ⟶ pb u j :=
  pb.lift (pb.fst .. ≫ perfection.proj p U) (pb.snd .. ≫ perfection.proj p S) (by
    exact (pb.isPullback (u.perfection p) (j.perfection p)).w_assoc (perfection.proj p B))

lemma projectPB_perf {S U B : Space k} (u : U ⟶ B) (j : S ⟶ B) :
    PerfectEquiv p (projectPB u j (p := p)) := by
  intro A _
  have hu := PerfectEquiv.proj p U A
  have hj := PerfectEquiv.proj p S A
  constructor
  · intro x y h
    exact Subtype.ext (Prod.ext (hu.1 (congrArg (·.val.1) h)) (hj.1 (congrArg (·.val.2) h)))
  · rintro ⟨⟨x,y⟩,e⟩
    obtain ⟨x,rfl⟩ := hu.2 x
    obtain ⟨y,rfl⟩ := hj.2 y
    exact ⟨⟨(x,y),(PerfectEquiv.proj p B A).1 e⟩,rfl⟩


variable [Finite E] [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]
  [Good (pt k)] [RatBoundAPI k]
  [ChowModelAPI k]

public lemma ray_window (D : View p k n E) {N : ℤ} (hi : D.r.High N)
    (hj : BHomotopy D.h) {t} (h : D.Lifts t) :
    Windowed (isoJet.ray t D.l) N := by
  have := D.usch
  have := D.qp
  have := D.zarF
  let a := D.r.a.along (perfection_projHom p)
  have hv : a.Invariant D.r.π := fun _ _ _ => D.r.torsor.inv _ _
  let r := D.r.rep.restrict (perfection_projHom p)
  have e : a.Equivariant r.affine D.r.j := fun _ _ _ => Prod.ext rfl (D.r.eqv ..)
  have he : D.turn.Equivariant (a.pb hv D.h) (projectPB D.r.π D.h) := fun _ _ _ => rfl
  have ht := D.brand.ac.isTwist a D.brand.torsor
  have hw := twistHigh ht D.r.isOpen e hi
  obtain ⟨n,_,hn⟩ := twist_pb ht hv D.h
  obtain ⟨_,ha⟩ := D.twist h
  obtain ⟨_,ef,hp⟩ := ha.compare_perf hn he (projectPB_perf _ _)
  have w := (hw.comp (hj.base (pb.isPullback n D.h).flip)).comp hp.homotopy.bhomotopy
  rw [ef] at w
  exact w

public lemma window (D : View p k n E) {N : ℤ} (hi : D.r.High N)
    (hj : BHomotopy D.h) {t} (h : D.Lifts t) : Window t N := by
  obtain ⟨_,_,hw⟩ := D.ray_window hi hj h
  exact ⟨_,_,_,by exact_mod_cast D.pos,hw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.View
