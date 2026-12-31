module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Round


/-!
# Badge overlay meet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

variable {J : Type} [Fintype J]

namespace Round
open Sum Classical
variable {C : Coin T J} (r : Round C)

open Finset

private def tag : r.cells → Option r.w.pos :=
  Sum.elim (fun _ ↦ none) (fun j ↦ some j.1)

private lemma base :
    fence r.frame.p (part r.tag none) = r.plain := by
  refine r.frame.fence_range _ inl ?_
  ext (x|x) <;> simp [part,tag]

private lemma one (i) :
    solo r.frame.p r.tag r.rsvp i = r.localMark i := by
  rw [localMark,C.mounted _ inl,solo,r.base]
  have h : part r.tag (some i) = Set.range (fun j ↦ inr (i,j)) := by
    ext (x|⟨x,y⟩) <;> simp [part,tag,eq_comm]
  rw [r.frame.fence_range _ _ h]
  rfl

private lemma distinct : Distinct r.frame.p r.tag := by
  have eq (j l k) (h : r.tag j = some l) (n : r.frame.p j k ≠ 0) : k = r.f l := by
    rcases j with j|⟨i,j⟩
    · cases h
    cases h
    exact of_not_not (fun a ↦ n (C.mount_off j a))
  exact fun _ _ _ _ _ a b u v ↦ r.f.injective ((eq _ _ _ a u).symm.trans (eq _ _ _ b v))

lemma joint_eval :
    r.stage.eval (joint r.frame.p r.rsvp) =
      r.stage.eval r.plain ⊓ univ.inf (fun i ↦ r.stage.eval (r.localMark i)) := by
  rw [(r.frame.shelter r.good).overlay_base r.tag _ r.distinct]
  · simp only [r.base,r.one]
  · exact fun _ ↦ C.clasp_on (fun _ ↦ rfl)

private def seats : Set r.rows := zone ∅ (zone ∅ {p | Quiet (C.pin p.2)})

private lemma off : (wall (d := T.d) r.frame.p).On r.seatsᶜ := by
  refine fence_on _ (fun j _ k n ↦ ⟨?_,fun h ↦ h⟩)
  rcases j with j|⟨i,j⟩
  · exact fun h ↦ h
  intro h
  change Quiet (C.pin j) at h
  apply n
  change ((C.mount j (r.f i)).ray k).wave = _
  by_cases e : k = r.f i
  · subst k
    rw [Coin.mount]
    exact (congrArg Ray.wave ((C.pin j).place_at (β := _) _ ())).trans (h.silent _)
  exact C.mount_off j e

lemma meet_connector :
    r.stage.eval (joint r.frame.p r.rsvp ⊓ univ.inf r.connector) =
      r.stage.eval (joint r.frame.p r.rsvp) ⊓
        univ.inf (fun i ↦ r.stage.eval (r.connector i)) := by
  apply (r.frame.shelter r.good).passives r.off _ inf_le_left
  · intro i; rw [connector]; split
    · exact Rule.On.top
    · exact C.bridge_on (fun _ h ↦ ⟨h,h⟩)
  · rintro _ (j|⟨i,j⟩) h
    · exact False.elim h
    · exact (show Quiet (C.pin j) from h).nopay

end Round
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
