module

public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri

/-!
# Links and coverage by pencils
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
open DG Lab _root_.CategoryTheory Probe.Pencil

/-- Elementary inputs: identification of packets, generation, stencils. -/
class Supply : Prop where
  iso {ι : Type} {S : Test ι} {a b} : S.Ranked → S.label a = S.label b →
    S.rank a = S.rank b → Nonempty (S.gen.obj a ≅ S.gen.obj b)
  gen {ι : Type} {S : Test ι} {p} : S.Ranked → S.T.triCat.Thick p →
    (∀ x, ∃ a, S.label a = x ∧ S.rank a = 1 ∧ p (S.gen.obj a)) → ∀ X, p X
  stencil {ι : Type} [Finite ι] {L : Lab ι} {z} : z ∈ L.tube →
    ∃ (σ : Type) (_ : Fintype σ) (s : Stencil σ ι), s.Full ∧ (∀ i, L.Pos (qr (s.dir i))) ∧
      ∃ w ∈ Probe.upper, s.route w = z

variable {ι σ τ : Type} {S : Test ι} {d : ℕ} [Finite σ] [Finite τ]
  {g : σ → ℕ} {g' : τ → ℕ} {s : Stencil σ ι} {s' : Stencil τ ι}
  {α : Probe.Pencil g S.T} {β : Probe.Pencil g' S.T} {w : σ → ℂ} {w' : τ → ℂ}

theorem linked (r : S.Rich d) (a : S.Staged α s) (b : S.Staged β s')
    {z} (hz : z ∈ S.cone.tube) (e : s.route w = z) (f : s'.route w' = z) :
    Linked α w β w' := by
  apply linked_of_open (s := {p | S.cone.Pos (s'.realLabel p.2 - s.realLabel p.1)})
  · exact S.cone.isOpen.preimage (by fun_prop)
  · intro i j lt
    simp only [Set.mem_ofPred_eq, Stencil.realLabel_spot, e, f]
    rw [spot_eq, spot_eq, sub_sub_sub_cancel_left, ← sub_smul]
    exact (mem_tube.mp hz).smul (sub_pos.mpr lt)
  intro x y h n hn
  obtain ⟨A,-,la,⟨i⟩⟩ := a x
  obtain ⟨B,-,lb,⟨j⟩⟩ := b y
  apply (DGCat.Shift.targetTri ..).toEquiv.subsingleton_congr.mpr
  apply (Linear.homCongr ℚ i (TriCat.shift_iso (C := S.T.triCat) j n).some).toEquiv.subsingleton_congr.mpr
  exact r.concentrated A B (by simpa [la,lb] using h) n hn.ne'

variable [Supply]

theorem generates (r : S.Rich d) (a : S.Staged α s) (hs : s.Full) :
    Generates α := by
  intro p hp h
  refine Supply.gen r.toRanked hp (fun x => ?_)
  obtain ⟨y,rfl⟩ := hs.surj_label x
  obtain ⟨A,u,l,⟨i⟩⟩ := a y
  exact ⟨A,l,u,hp.retract (.ofIso i.symm) (h y)⟩

/-- A full positive stencil yields a positive generating pencil. -/
theorem positive (r : S.Rich d) (a : S.Staged α s) (hs : s.Full)
    (dir : ∀ i, S.cone.Pos (qr (s.dir i))) : Positive α := by
  have := r.finite
  exact ⟨generates r a hs, fun _ hw =>
    linked r a a ((hs.enters_of_dir fun i => (dir i).nn).maps hw) rfl rfl⟩

theorem cover (r : S.Rich d) {z} (hz : z ∈ S.cone.tube) :
    ∃ (σ : Type) (_ : Fintype σ) (s : Stencil σ ι), s.Full ∧
      (∀ i, S.cone.Pos (qr (s.dir i))) ∧ ∃ g, Nonempty (S.Pencil g s) ∧
        ∃ w ∈ Probe.upper, s.route w = z := by
  have := r.finite
  obtain ⟨σ,f,t,h,p,w⟩ := Supply.stencil hz
  obtain ⟨g,-,e⟩ := r.pencil t p
  exact ⟨σ,f,t,h,p,g,e,w⟩

theorem operator [RoofLaw] : OperatorLaw where
  operator r hz := by
    obtain ⟨σ,f,s,h,p,g,⟨q⟩,w,hw,e⟩ := cover r hz
    exact ⟨σ,f,g,s,q.arm,w,q.staged,e,(positive r q.staged h p).atParam hw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
