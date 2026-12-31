module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff
public import OAI.NumberTheory.Langlands.Probe.PricingAPI

/-!
# Tester piano: playing arbitrary projective price readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab _root_.CategoryTheory


variable {ι σ : Type} {S : Test ι}

section
variable [Finite σ] {g : σ → ℕ} {s : Stencil σ ι}

variable (S) in
/-- Each probe line goes to a unit packet (up to iso), at the stencil label. -/
def Staged (α : Diag (Probe.shape ℚ g) S.T) (s : Stencil σ ι) : Prop :=
  ∀ x : σ → ℚ, ∃ a : S.Packet, S.rank a = 1 ∧ S.label a = s.label x ∧
    Nonempty (α.ob (Probe.corner g x) ≅ S.gen.obj a)

variable [RoofLaw]

/-- An arm reads a probe line exactly as a unit packet. -/
@[instance_reducible] def Pencil.arm (p : S.Pencil g s) : Diag (Probe.shape ℚ g) S.T :=
  Probe.ofKS p.view (fun x i _ => p.isZero_koszul x i)

theorem Pencil.arm_ob (p : S.Pencil g s) (x : σ → ℚ) :
    p.arm.ob (Probe.corner g x) = S.gen.obj (p.f.obj (Probe.bundle g x)) := by
  exact congrArg S.q.ob (cpx.map_single p.f _)

theorem Pencil.staged (p : S.Pencil g s) : S.Staged p.arm s :=
  fun x => ⟨_,p.rank x,p.label x,⟨eqToIso (p.arm_ob x)⟩⟩

end

class PianoLaw [Probe.PricingAPI] : Prop where
  read {ι σ : Type} {S : Test ι} {d : ℕ} {C : DGCat.{0}} [Stable C] [Fintype σ]
    {g : σ → ℕ} {s : Stencil σ ι} {α : Diag (Probe.shape ℚ g) S.T} {w : σ → ℂ}
    (P : {p : Price C.triCat // p.Complete}) {h} :
    S.Rich d → S.Staged α s → w ∈ Probe.upper → s.route w ∈ S.cone.tube →
    ((S.venue P.val h).P.price (s.route w)).Display (Probe.price g P w) (α.pre C).h

variable [Probe.PricingAPI] [PianoLaw] {d : ℕ} {C : DGCat.{0}} [Stable C] [Fintype σ]
    {g : σ → ℕ} {s : Stencil σ ι} {α : Diag (Probe.shape ℚ g) S.T} {w : σ → ℂ}

theorem Staged.display (a : S.Staged α s) (r : S.Rich d)
    (P : {p : Price C.triCat // p.Complete})
    (hw : w ∈ Probe.upper) (hz : s.route w ∈ S.cone.tube) {h} :
    ((S.venue P.val h).P.price (s.route w)).Display (Probe.price g P w) (α.pre C).h :=
  PianoLaw.read P r a hw hz

theorem Pencil.display [RoofLaw] (p : S.Pencil g s) (r : S.Rich d)
    (P : {p : Price C.triCat // p.Complete})
    (hw : w ∈ Probe.upper) (hz : s.route w ∈ S.cone.tube) {h} :
    ((S.venue P.val h).P.price (s.route w)).Display (Probe.price g P w) (p.arm.pre C).h :=
  p.staged.display r P hw hz

end OAI.NumberTheory.Langlands.LatticeModifications.Test
