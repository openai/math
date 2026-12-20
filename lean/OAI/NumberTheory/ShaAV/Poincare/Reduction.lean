module

public import OAI.NumberTheory.ShaAV.NoBad
public import OAI.NumberTheory.ShaAV.NoSimpleBad
public import OAI.NumberTheory.ShaAV.Poincare.Complement
public import OAI.NumberTheory.ShaAV.Line.Reembed
import OAI.NumberTheory.ShaAV.Poincare.Descent
import OAI.NumberTheory.ShaAV.Poincare.Torsion
import OAI.NumberTheory.ShaAV.Twist.Unbounded


namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {H K : AddSubgroup X}

/-- There are twists of unbounded period over a fixed number field. -/
private def Bad (X : AV) : Prop :=
  ∃ (F : Amb) (d : X.Defined F), NumberField F ∧ (X.auto d).Unbounded

private theorem unbounded_factor {F : Amb} {d : X.Defined F}
    (u : (X.auto d).Unbounded)
    {h : X.GoodSubgroup H} {k : X.GoodSubgroup K}
    (dh : h.av.Defined F) (dk : k.av.Defined F)
    (hsup : H ⊔ K = ⊤) (hinf : Finite ↥(H ⊓ K)) :
    (h.av.auto dh).Unbounded ∨ (k.av.auto dk).Unbounded := by
  obtain ⟨f, g, n, hn, e, equiv⟩ := exists_projections hsup hinf
  have eh (σ : fixer F) := h.val_act (dh.pv σ.property)
  have ek (σ : fixer F) := k.val_act (dk.pv σ.property)
  have ef (σ : fixer F) := equiv ((X.auto d).actHom σ)
    ((h.av.auto dh).actHom σ) ((k.av.auto dk).actHom σ) (eh σ) (ek σ)
  exact u.via_two f H.subtype g K.subtype (fun σ x ↦ (ef σ x).1) eh
    (fun σ x ↦ (ef σ x).2) ek n hn e

variable [TorusKit]

private theorem bad_factor (hx : Bad X)
    (h : X.GoodSubgroup H) (k : X.GoodSubgroup K)
    (hsup : H ⊔ K = ⊤) (hinf : Finite ↥(H ⊓ K)) :
    Bad h.av ∨ Bad k.av := by
  obtain ⟨F, d, hF, u⟩ := hx
  obtain ⟨L, hL, hFL, dh⟩ := h.descends d
  obtain ⟨M, hM, hLM, dk⟩ := k.descends (d.mono hFL)
  have hFM := hFL.trans hLM
  have u' : (X.auto (d.mono hFM)).Unbounded := u.extend hFM
  exact (unbounded_factor u' (dh.mono hLM) dk hsup hinf).imp
    (fun uh ↦ ⟨_, _, hM, uh⟩) (fun uk ↦ ⟨_, _, hM, uk⟩)

variable [PV.CubeLaw]

/-- Minimize 2-torsion. A proper abelian subvariety cannot be bad;
hence its complement is bad, thus not proper. -/
private theorem simple_min (hx : Bad X)
    (ih : ∀ Y : AV, Nat.card (Y.torsion 2) < Nat.card (X.torsion 2) → ¬ Bad Y) :
    X.Simple where
  nontrivial := by
    obtain ⟨_, _, _, u⟩ := hx
    have := u.infinite
    infer_instance
  finite J hc hne := by
    obtain ⟨H, hle, h, hi⟩ := AV.exists_goodSubgroup hc
    have hn : H ≠ ⊤ := ne_top_of_le_ne_top hne hle
    obtain ⟨K, k, hsup, hinf⟩ := h.complement
    have hk : Bad k.av :=
      (bad_factor hx h k hsup hinf).resolve_left (ih _ (h.card_lt hn))
    have he : K = ⊤ := not_not.mp (fun hkn ↦ ih _ (k.card_lt hkn) hk)
    rw [he, inf_top_eq] at hinf
    exact finite_of_relIndex hle hi hinf

public instance [ReembedKit] [NoSimpleBad] : NoBad where
  ok X F hF d u := by
    have all : ∀ A : AV, ¬ Bad A := by
      intro A₀
      refine (measure (fun A : AV ↦ Nat.card (A.torsion 2))).wf.induction
        (C := fun A ↦ ¬ Bad A) A₀ ?_
      intro A ih hx
      have := simple_min hx ih
      obtain ⟨L, dA, hL, uA⟩ := hx
      obtain ⟨B, e, r, -, hB, equiv⟩ := reembed A
      letI := A.top
      letI := B.top
      have hs : B.Simple := AV.simple_of_equiv e fun _ hc ↦ hc.preimage r.continuous
      have dB : B.Defined L := fun g hg ↦ (equiv g (dA hg)).1
      exact NoSimpleBad.ok B L dB (uA.via_iso e (fun σ ↦ (equiv _ (dA σ.property)).2))
    exact all X ⟨F, d, hF, u⟩

end SAV
