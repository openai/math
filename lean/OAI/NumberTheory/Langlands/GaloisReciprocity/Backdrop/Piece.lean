module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.KilnAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.RakeAPI.Rake
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.AxisDiagonal
public import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel

/-!
# Parameters sufficient for one piece of the kiln
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open Filter ArithmeticIntersections FundamentalCurve
open scoped Ac Topology

variable {B : Base} {T : Tower B}

theorem kiln_post [B.R.Ambient] (c : Backdrop T) (A : T.Atlas) [A.Valid]
    (w : ℝ) (F : Profile c.sky.G) :
    (c.seat A).l.kernel w F = A.label.kernel w (F.pull c.q.proj) :=
  A.labelValid.kernel_post A.tapeValid c.q.proj c.q.proj_surjective w F

/-- Two inputs to a seam at width `e`. A catalyst slot `g` of
mass `e - m` and the (larger than `m`) diagonal profile `f`. -/
structure Spark (c : Backdrop T) (e : ℝ) where
  f : Profile T.K
  g : Profile c.sky.G
  m : ℝ
  pos : 0 < m
  regular : c.sky.Regular g
  lsc : LowerSemicontinuous f
  mass : g.mass = e - m
  lt_mass : m < f.mass
  lt_moment : m < f.moment

namespace Spark

variable {c : Backdrop T} {d e : ℝ} (s : c.Spark e)

include s in
theorem width : 0 < e := by
  have h := s.g.mass_nonneg
  rw [s.mass] at h
  exact s.pos.trans_le (sub_nonneg.mp h)

def charge : ℝ :=
  ((c.sky.energy s.g).toReal + s.g.moment) / s.m

variable [B.Valid] [B.R.Ambient] [T.Valid] [SecondCountableTopology T.K]
    [LevelSourceAPI] [KernelAPI] (A : T.Atlas) [A.Valid] (h : e ≤ d)

def seam : (c.seat A).Seam d e :=
  ⟨s.m, s.g, (A.unaryDiagonal (s.width.le.trans h) s.width.le s.f.dual).val⟩

theorem valid [c.Valid] [A.Unit] [RakeAPI] : (s.seam A h).Valid :=
  RakeAPI.rake c A s.width h _ s.pos s.mass s.regular
    (A.unaryDiagonal_clear (s.width.le.trans h) s.width.le _) s.f s.lsc s.lt_mass s.lt_moment
    (fun _ _ hr ↦ A.unaryDiagonal_le (s.width.le.trans h) s.width.le hr.dual)

variable [T.ProductLaws]

omit [KernelAPI] in
theorem transversality {x y : Bool} (hne : x ≠ y) :
    A.kernel y s.width.le s.f ⊓ A.kernel x s.width.le (s.g.pull c.q.proj) = ⊥ :=
  A.inf_kernel_pair_eq_bot hne.symm s.width.le (by
    rw [s.g.mass_pull _ c.q.proj_surjective, s.mass]
    linarith only [s.lt_mass])

theorem fired : c.Fired A (s.width.le.trans h) s.width.le (s.seam A h) s.f where
  mass_pos := s.pos.trans s.lt_mass
  disjoint x y hne := by
    have hc : (s.seam A h).N = A.label.kernel e (s.g.pull c.q.proj) := c.kiln_post A e s.g
    rw [hc]
    exact s.transversality A hne
  sections x y _ := by
    rw [A.braid_sections_kernel s.width.le _ y x s.lsc]
    exact (T.enter_incl x _).symm

end Spark

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
