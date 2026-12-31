module

public import OAI.NumberTheory.Langlands.Study
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Regular Witt and module functions — definitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Study

open BLine Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable (S : Study (Tilt p (Cp p))) (V : Set (BLine (Tilt p (Cp p))))

/-- All Witt coordinates regular near V. -/
def WRegOn (f : K → A) : Prop :=
  ∀ n : ℕ, S.RegOn V (fun z ↦ ((f z).coeff n : K))

variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]

/-- Functions into a module, agreeing as germs on V with a finite sum of
regular scalar multiples of fixed generators. -/
inductive MRegOn : (K → M) → Prop where
  | atom {w : K → A} (h : WRegOn S V w) (m : M) :
      MRegOn (fun z ↦ w z • m)
  | add {f g} (hf : MRegOn f) (hg : MRegOn g) : MRegOn (fun z ↦ f z + g z)
  | congr {f g} (hf : MRegOn f) (he : ∀ x ∈ V, f =ᶠ[x.cn] g) : MRegOn g

end OAI.NumberTheory.Langlands.Study

