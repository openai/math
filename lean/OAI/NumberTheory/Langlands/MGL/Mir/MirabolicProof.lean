module

public import OAI.NumberTheory.Langlands.MGL.MirabolicAPI
public import OAI.NumberTheory.Langlands.MGL.Mir.Partial

/-!
# Global mirabolic expansion

Proof of `HaveMirabolic`. Compare P6 `pu:mirabolic`, `inv:identity`.

* `Phi`: period of an automorphic function on the radical of shape k+1,1,...
* `series`: a sum of W indexed by rank-k rational cosets.

Both successive column coefficients for the last character recover the previous stage.
Hence if the final stages agree so do the first; this recovers W as a Whittaker period.
Conversely in the cusp case if the first stages agree all do, by vanishing
constant coefficients and uniqueness of the stage (Fourier uniqueness).
-/

public section
namespace OAI.NumberTheory.Langlands.MGL.Mir

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable {ψ : AddCharacter (Adele F)} {W f : MGL n (Adele F) → ℂ}

open scoped Classical

section Step

variable [HaveUnipotentDHaar F]

theorem recover (p : Packet ψ W) (hf : NForm f)
    {k} (h : k+1 ≤ n)
    (he : Phi h ψ f = series (pre h) W) :
    whittakerCoeff ψ f = W := by
  induction k with
  | zero =>
    rwa [Phi_one h p.global hf, series_zero] at he
  | succ k ih =>
    obtain ⟨μ,hμ⟩ := vec_period (F := F) (k+1)
    apply ih (pre h)
    rw [← Phi_last h p.global hf hμ, he, p.proj_last h hμ]

theorem build (p : Packet ψ W) (hs : Separates ψ)
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g)
    (hu : IsCuspidal f)
    (he : whittakerCoeff ψ f = W)
    {k} (h : k+1 ≤ n) :
    Phi h ψ f = series (pre h) W := by
  have hf := NForm.full hc hr
  induction k with
  | zero =>
    rw [Phi_one h p.global hf,he,series_zero]
  | succ k ih =>
    obtain ⟨μ,hμ⟩ := vec_period (F := F) (k+1)
    have hk : 0 < k+1 := Nat.succ_pos k
    apply (Phi_stage h p.global hc hr).unique (p.stage h) p.global hs hμ
    · rw [Phi_zero h hk p.global hf hu hμ,p.proj_zero h hμ hk]
    · rw [Phi_last h p.global hf hμ, p.proj_last h hμ, ih (pre h)]

theorem Packet.reverse (p : Packet ψ W) (hn : 0 < n) :
    whittakerCoeff ψ (mirabolicW W) = W := by
  have hf := NForm.of_unip (p.continuous_mir hn) (p.n_inv_mir hn)
  cases n with
  | zero => cases hn
  | succ n =>
    apply recover p hf le_rfl
    rw [Phi_top,p.whole]

theorem Packet.expand (p : Packet ψ W) (hs : Separates ψ) (hn : 0 < n)
    (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g)
    (hu : IsCuspidal f) (he : whittakerCoeff ψ f = W) :
    mirabolicW W = f := by
  cases n with
  | zero => cases hn
  | succ n =>
    rw [← p.whole, ← build p hs hc hr hu he le_rfl, Phi_top]

end Step

theorem Packet.zero (hψ : ψ.IsGlobal) : Packet (n := n) ψ 0 :=
  ⟨hψ, continuous_const, AddCharacter.IsWhittaker.zero, fun _ _ =>
    ⟨0,summable_zero,fun γ g _ => by simp [mirTerm]⟩⟩

theorem injective [HaveUnipotentDHaar F] (hψ : ψ.IsGlobal) (hs : Separates ψ)
    (hn : 0 < n) (hc : Continuous f) (hr : ∀ γ g, f (rat γ * g) = f g)
    (hu : IsCuspidal f) (hz : whittakerCoeff ψ f = 0) :
    f = 0 := by
  rw [← (Packet.zero hψ).expand hs hn hc hr hu hz]
  funext g
  simp [mirabolicW]

variable (F)

/-- `HaveMirabolic`, given the unipotent Haar, theta and separation inputs. -/
theorem main [HaveUnipotentDHaar F] [HaveTheta F]
    (hv : ∀ n, Continuous (Adele.vecHeight (ι := Fin n) (F := F)))
    (hs : ∀ {ψ : AddCharacter (Adele F)}, ψ.IsGlobal → Separates ψ) :
    HaveMirabolic F where
  coeff_integrable ψ _ hc hr := coeff_integrable ψ (NForm.full hc hr)
  coeff_add ψ _ _ hc hr hc' hr' := coeff_add ψ (NForm.full hc hr) (NForm.full hc' hr')
  coeff_continuous_family ψ _ _ _ hc hr := coeff_family ψ hc hr
  coeff_continuous ψ _ hc hr := coeff_cont ψ (NForm.full hc hr)
  coeff_whittaker hψ _ hc hr := coeff_whittaker hψ (NForm.full hc hr)
  coeff_tilde hψ _ hc hr := coeff_tilde hψ hc hr
  cusp_contra hc hr hu := cusp_contra hc hr hu
  mirabolicW_continuous hn _ hψ _ hW := (packet (hv _) hn hψ hW).continuous_mir hn
  mirabolicW_summable hn _ hψ _ hW := (packet (hv _) hn hψ hW).summable_mir
  mirabolicW_coeff hn _ hψ _ hW := (packet (hv _) hn hψ hW).reverse hn
  expansion hn _ hψ _ hc hr hu hW := (packet (hv _) hn hψ hW).expand (hs hψ) hn hc hr hu rfl
  expansion_theta hn _ hψ _ hc hr hu hW _ hΦ g :=
    let p := packet (hv _) hn hψ hW
    theta_eq hn p hr (p.expand (hs hψ) hn hc hr hu rfl)
      (HaveTheta.equal_compact hn hW hΦ) g
  expansion_adj _ _ hψ _ hc hr hu hW g := by
    have p := packet (hv _) (Nat.succ_pos _) hψ hW
    rw [series_adj,p.whole,p.expand (hs hψ) _ hc hr hu rfl]
    exact Nat.succ_pos _
  coeff_ne_zero hn _ hψ _ hc hr hu hf hz := hf (injective hψ (hs hψ) hn hc hr hu hz)

end OAI.NumberTheory.Langlands.MGL.Mir
