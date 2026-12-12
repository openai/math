module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RadicalBranches
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TorusFrames
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.MarkingCovariance

/-!
# Covariance of radical branches

Distinguished roots match after relabeling a change of marking. The matching roots give the
corresponding covariance of endpoint transport.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.LinearAlgebra.Matrix (permuteJets)
open Polylogarithm Matrix

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}

namespace EndpointRoots

/-- Conditional branch rule. -/
structure Ready (a : EndpointRoots s c i N) (v : AbsoluteValue ℂ ℝ) (ζ : ℂ) : Prop where
  ne (q) : a.r q ≠ 0
  branch (j) : v (rise ζ a.r j) < 1 → Radicals.Branch N v (rise ζ a.r j) (a.w j)

lemma Settled.ready {a : EndpointRoots s c i N} {v ζ} (h : a.Settled v ζ) : a.Ready v ζ :=
  ⟨h.ne,fun j _ => h.branch j⟩

end EndpointRoots

variable [NeZero N]

lemma analyticRoots_ready (c : s.Code) (i : s.Q) (x : s.Q → ℂ)
    {v : AbsoluteValue ℂ ℝ} (hv : ∀ z, v z = ‖z‖) :
    (analyticRoots c i N x).Ready v (spin (1 / N)) := by
  refine ⟨fun _ => spin_ne _, fun j hj => ?_⟩
  have hfoil : 1 + rise (spin (1 / N)) (analyticRoots c i N x).r j = sheetFactor (dot j.1.val x) j.2 := by
    rw [sheetFactor_dot, sub_eq_add_neg]
    rfl
  have h := Radicals.Branch.of_arch (N := N) hv hj
  rewrite [hfoil] at h
  change Radicals.Branch _ _ _ (spin (principalSheetLog (dot j.1.val x) j.2 / N))
  rewrite [spin.eq_1 (principalSheetLog _ _ / _), principalSheetLog, ← mul_div_assoc, mul_div_cancel₀ _ tatePeriod_ne_zero]
  exact h

variable {ζ η : ℂ} {χ : (ZMod N)ˣ} {d : s.Q → ZMod N}

omit [NeZero N] in
lemma one_mark (hζ : IsPrimitiveRoot ζ N) :
    ζ = ζ ^ (1 : ZMod N).val := by
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_one]

private lemma carry {v : AbsoluteValue ℂ ℝ} {a a' : EndpointRoots s c i N}
    (ha : a.Ready v ζ) (ha' : a'.Settled v η)
    (hrise : ∀ j, rise η a'.r j = rise ζ a.r (s.relabel c i χ d j)) :
    a.Good ζ ∧ ∀ j, a'.w j = a.w (s.relabel c i χ d j) := by
  have h : a.Settled v ζ := by
    refine ⟨ha.ne, fun j => ha.branch _ ?_⟩
    obtain ⟨j,rfl⟩ := (s.relabel c i χ d).surjective j
    rw [← hrise]
    exact (ha'.branch j).small
  refine ⟨h.good,fun j => (ha'.branch j).unique ?_⟩
  rw [hrise]
  exact h.branch _

private lemma rise_move (hζ : IsPrimitiveRoot ζ N) (mark : η = ζ ^ (χ : ZMod N).val)
    {r r' : s.Q → ℂ} (hr : ∀ q, r' q = ζ ^ (d q).val * r q)
    (j : s.Sheet c i (ZMod N)) : rise η r' j = rise ζ r (s.relabel c i χ d j) := by
  rw [mark]
  exact congrArg Neg.neg (relabel_mono (A := ℂ) hζ χ d j (v := r) (v' := r') hr)

variable {m : Type} [Fintype m] [DecidableEq m]
variable (D : ℕ) (p : GL s.Wire (ZMod N) →* Equiv.Perm m)

lemma transition_relabel (v : AbsoluteValue ℂ ℝ)
    (hζ : IsPrimitiveRoot ζ N)
    (χ : (ZMod N)ˣ) (d e : s.Q → ZMod N)
    (mark : η = ζ ^ (χ : ZMod N).val)
    (off : ∀ q, q ≠ i → d q = e q)
    {a b a' b' : EndpointRoots s c i N}
    (ha : a.Ready v ζ) (hb : b.Ready v ζ)
    (ha' : a'.Settled v η) (hb' : b'.Settled v η)
    (hra : ∀ q, a'.r q = ζ ^ (d q).val * a.r q)
    (hrb : ∀ q, b'.r q = ζ ^ (e q).val * b.r q) :
    rootTransport D p η a' b' =
      permuteJets D (p (s.twist χ e)) * rootTransport D p ζ a b * (permuteJets D (p (s.twist χ d)))⁻¹ := by
  obtain ⟨ga,wa⟩ := carry ha ha' (rise_move hζ mark hra)
  obtain ⟨gb,wb⟩ := carry hb hb' (rise_move hζ mark hrb)
  exact rootTransport_relabel p D hζ
    ⟨ga,ha'.good,mark,hra,wa⟩ ⟨gb,hb'.good,mark,hrb,wb⟩ off

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
