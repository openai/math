module

public import OAI.NumberTheory.Langlands.GM.Cell
public import OAI.NumberTheory.Langlands.GM.Steady

/-!
# Normalizer acts on wings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


lemma Twirl.aisle_ad (h : Twirl a θ) {r s : Weight G → Prop}
    (hs : ∀ α, r α → s (θ α)) (hx : X ∈ aisle r) : adG a X ∈ aisle s := by
  have : aisle r ≤ (aisle s).comap (adG a).toLinearMap :=
    aisle_le fun α ha _ hx => (h.ray hx).aisle_mem (hs α ha)
  exact this hx

lemma Twirl.wing_conj (h : Twirl a θ) {r s : Weight G → Prop}
    (hs : ∀ α, r α → s (θ α)) (hb : b ∈ wing r) : a * b * a⁻¹ ∈ wing s := by
  refine wing_induct (fun b => a * b * a⁻¹ ∈ wing s) ?_ ?_ b hb
  · intro X hx
    rw [← uexp_conj]
    exact uexp_wing (h.aisle_ad hs hx)
  · intro c d hc hd
    rw [show a * (c*d) * a⁻¹ = a * c * a⁻¹ * (a * d * a⁻¹) by group]
    exact (wing s).mul_mem hc hd

lemma Steady.up_conj (h : Steady a θ) (hb : b ∈ UpWing G) : a * b * a⁻¹ ∈ UpWing G :=
  h.wing_conj (fun _ => h.pos) hb

lemma Steady.down_conj (h : Steady a θ) (hb : b ∈ DownWing G) : a * b * a⁻¹ ∈ DownWing G :=
  h.wing_conj (fun α ha => show Pos (-θ α) by rw [← map_neg]; exact h.pos ha) hb

lemma HasCut.tor_steady (h : HasCut G) (t : Tor G) :
    Steady (torPoint t) (AddEquiv.refl (Weight G)) := by
  refine ⟨⟨h.tor_mem _, fun z => adG_fix ?_⟩, fun _ => rfl⟩
  rw [dHt_eq, val_torPoint, Commute, SemiconjBy, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]
