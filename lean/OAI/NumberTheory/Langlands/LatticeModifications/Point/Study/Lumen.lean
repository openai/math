module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Ceremony
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.Cased
import OAI.NumberTheory.Langlands.LatticeModifications.PointFull

/-! Background revenues of a dressed study. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Study

open _root_.Filter Terrain

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {B : Backdrop} {I : Type} (o : Beacon B I)
  {l : S.Scope o.p} (s : Study l I)

variable [Serre.Available.{0}]

def Subsidized :=
  ∀ᶠ W : ℚ in atTop, ∀ D : Dress, D.W = W → s.Wears D →
    ∀ hc (v : Viewport s.U), v.Macro → ∀ d > 0, ∀ x ∈ Set.Ioo 0 (s.u+1),
      (s.lease o D).Paid hc v d x

structure Festival (D : Dress) : Prop where
  tier : ∃ n, ∀ᶠ i in s.U.f, ∀ d > 0, ∀ x ∈ (s.lease o D).area i d, x.Tier n
  evening : (s.evening o D).Valid s.U
  usual : s.Usual o D
  paid : ∃ hc, ∀ v : Viewport s.U, v.Macro → ∀ d > 0, (s.lease o D).Paid hc v d s.u
  full : (s.lease o D).job.Full s.U s.u

variable {s o}

lemma Subsidized.festival (h : s.Subsidized o)
    (inc : ∀ D, s.Wears D → s.Usual o D) (rank : ∀ i, (o.vox i).RankLaw) :
    ∀ᶠ W : ℚ in atTop, ∀ D : Dress, D.W = W → s.Wears D → s.Festival o D := by
  filter_upwards [h] with W h D e w
  have fare := h D e w
  have valid : (s.day o D).Valid s.U := w.valid.capsule_valid rank ..
  have un : s.u ∈ Set.Ioo 0 (s.u+1) := ⟨s.pos, lt_add_one _⟩
  refine ⟨?_,w.valid.capsule_valid rank ..,inc D w,
    ⟨valid,fun _ m _ p => fare _ _ m _ p _ un⟩,?_⟩
  · obtain ⟨n,k⟩ := s.r.allows_spot (s.light.cased s.native) w.hull
    exact ⟨n,k.mono fun _ k _ p _ hx => (k _ p _ hx).1⟩
  · refine Lease.full ?_ ?_ (fun _ m _ => fare valid _ m _ one_pos _) un
    · exact (continuous_const.mul s.blot.rent_continuous).continuousOn
    · intro x hx y _ l
      exact mul_le_mul_of_nonneg_left (s.blot.rent_mono s.native.pos hx.1 l)
        (s.t.sched.sigma_pos _).le

variable (s)

omit [Serre.Available] in
lemma usual_regular (z : I → Badge → ℕ) (inc : o.Income l) (D : Dress)
    (h : (s.regular z).Wears D) :
    (s.regular z).Usual o D := by
  have face : D.hull.face = (s.regular z).f := D.hull_face.trans h.face
  exact (inc (s.regular z).climate (s.regular z).fits (z := z) ⟨face.le,h.valid.flight⟩
    ⟨_, D.keep_sub D.a_keep⟩).paid (by simp [h.hull])

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Study
