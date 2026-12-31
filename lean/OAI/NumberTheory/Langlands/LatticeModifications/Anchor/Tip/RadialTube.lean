module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tip

/-!
# Focusing on a shallow inlet

Along a ray of link fees. Coverage transfers inward, by the
single-tube chord rule.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tip

open Bay Filter _root_.Topology
open Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {w : S.clock.Panel → ℝ} {j t T : ℝ} {Ω : Set (Offset S.n F)}

variable [GenericKit.{0}] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges} {x z : ℕ}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LengthComplete (C i)]
  {c : Capsule C (r.poses A)} {hc : c.Valid U} {v : Viewport U}

lemma focus {hx : x ∈ A.slots} (h : Tip c hc v ⟨x,hx⟩ w) (hne : x ≠ z)
    (native : S.clock.Native p ((y x).order false) w)
    (ht : 0 < t) (lt : t < T) {a}
    (pay : (c.book hc v).book.surface.Covers a
      (r.inlet A v (r.Home U A) x z w T Ω) (fun _ => j*T)) :
    (c.book hc v).book.surface.Covers a
      (r.inlet A v (r.Home U A) x z w t Ω) (fun _ => j*t) := by
  rintro b ⟨hb,hg⟩
  have zero : Tested c hc v a Set.univ 0 :=
    (c.book hc v).book.surface.covers_free (fun _ _ => le_rfl)
  rw [show j*t = (1 - (t-0)/(T-0))*0 + (t-0)/(T-0)*(j*T) by
    have hp : 0 < T := ht.trans lt
    rw [mul_zero,zero_add,sub_zero,sub_zero,mul_comm j T,← mul_assoc,div_mul_cancel₀ _ hp.ne',
      mul_comm]]
  refine h.soft native zero pay le_rfl ht lt hb ?_
  have ev : ∀ᶠ p in b.f, p.2.Linked x z w (v.width p.1 * t) Ω := hg
  filter_upwards [ev] with p hp
  obtain ⟨_,hz,g,hg,L,e,c⟩ := hp
  refine ⟨_,Tags.String.Contact.symm c,fun Q wob => ⟨fun _ => trivial, fun h => ?_⟩⟩
  refine ⟨hx,hz,g,hg,?_⟩
  rw [wob.rest ⟨z,hz⟩ (fun h => hne (congrArg Subtype.val h.symm))]
  exact ⟨L.trans (congrArg ((Offset.adel g)⁻¹ • ·) wob.label.symm), e, Tags.String.Contact.symm h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tip
