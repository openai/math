module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Stage
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Run
public import OAI.NumberTheory.Langlands.Yard

/-!
# Fuel for one-axis compression
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
open Restr Restr.Packet Fold Search Beacon Filter

def size (w : dawn.Ω) : PosReal := ⟨(dawn.cfg w).Λ,(dawn.cfg w).Λ_pos dawn.c_pos⟩

def Pricing : Prop :=
  ∀ {K P : GField} {r : Request K P} (y : Yard r) {c : ℝ}, y.s.Price c → 1 ≤ c →
    ∀ᶠ w in dawn.W.f,
      ∀ {S : Type} [CompleteLattice S] [Ranked S] [CutOK S]
        {E : Degree S} {H : Score y.L → Score S},
        BasicCompartment (size w).val (y.s.R.degree (y.s.tile y.W)) E H →
          y.b.Prices (dawn.cfg w) H (fun u => -E u) y.W

def Sound : Prop :=
  ∀ {K P : GField} {r : Request K P} (y : Yard r) {c : ℝ}, y.s.Price c → 1 ≤ c →
    ∀ {Ω : Type} {l : Panel.Law Ω} {Λ : ℝ} {D : Stage y.s.rooms (y.s.tile y.W) Ω},
      D.Valid Λ l → y.b.Echoes D.H (fun u => -D.degree u) y.W

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
