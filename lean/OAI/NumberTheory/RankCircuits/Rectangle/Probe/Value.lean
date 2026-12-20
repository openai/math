module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Wave
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Depth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

open Module

/-- Witness of colength of a cell restriction -/
def Value (D : P.Pane) (w : World S p α) (E : Frame S) (c : Band) {L : Type}
    (f : α → L → 𝓞 K) (r : ℝ) : Prop :=
  ∃ X : Plane P L, D.plinth L ≤ X ∧ waves w E c f ∈ extend X w.M.A ∧ r ≤ P.len X ⊤

namespace Mesh
variable (g : Mesh p)

/-- Coupon at a fixed mesh. -/
def Coupon (P : WPrism ν J) (w : World S p α) (k : ℕ) (h : ℝ) {L : Type}
    (f : α → L → 𝓞 K) (r : ℝ) : Prop :=
  ∃ (E : Frame S) (a : g.Tile → ℝ),
    (∀ i, Value ((g.scanner P E k h).pane i) w E (g.cell i) f (a i)) ∧
    r ≤ ∑ i, (g.cell i).mu * a i

variable {F : Type} [Field F] [NumberField F] {G : Setup F S}
  {C : Ctx G.flow} {v : FinEmb F p}

variable [Flow.Laws G.flow] [Probing G]
  {L : Type} [Fintype L] (b : Basis ι ℤ (𝓞 K)) (x : Desk G α)
  {k : ℕ} {h : ℝ} {f : α → L → 𝓞 K}

lemma price {r} (hs : 0 ≤ h) (c : g.Coupon P (x.world ⟨p,v⟩) k h f r) :
    Pays x.ctx v 0 (.exact h (digit p k ∘ (stave b ∘ f)))
      (Nat.card (L × ι) * k * (ell p * (h*(1+g.err)) + P.μ) - r) := by
  obtain ⟨E,a,values,le⟩ := c
  choose X floor ext gain using values

  let M := g.scanner P E k h
  have fit : M.Fits h := g.scanner_fits _ _ _ _
  let Y := fun i => flat b (X i)
  have floorY : M.floor _ ≤ Y := fun i =>
    ((M.pane i).flat_plinth b).ge.trans ((flat_le b).mpr (floor i))
  have reads : M.Reads h (x.world ⟨p,v⟩) (stave b ∘ f) Y :=
    fun i => (M.ray i).hear_extended _ b (fit i) (ext i)
  refine (M.rebate x (stave b ∘ f) fit hs floorY reads).relax (sub_le_sub ?_ ?_)
  · rw [M.total]
    exact mul_le_mul_of_nonneg_left (g.depth_total P hs) (by positivity)
  · exact le.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((gain i).trans (colength_flat b _).ge) (g.cell i).mu_pos.le)


/-- Transfer through coefficients. -/
private lemma absorb {d t r s e μ h l c n : ℝ}
    (hl : 0 ≤ l) (hn : 0 ≤ n) (hs : 0 ≤ h) (he : 0 ≤ e)
    (small : e ≤ s) (small' : μ ≤ s)
    (pay : d ≤ t + (n * (l * (h * (1+e)) + μ) - (r - e*c))) :
    d ≤ t + (n*(l*h) - r) + s * (1 + n*(l*h+1) + |c|) := by
  have p := calc
    d ≤ t + (n * (l * (h * (1+e)) + μ) - (r - e*c)) := pay
    _ ≤ t + (n * (l * (h * (1+s)) + s) - (r - s*|c|)) := by
      have m : e*c ≤ s*|c| := (mul_le_mul_of_nonneg_left (le_abs_self _) he).trans
        (mul_le_mul_of_nonneg_right small (abs_nonneg _))
      gcongr
  linarith

lemma limit [IsGalois ℚ K] [PrismAPI] (hs : 0 ≤ h) {r} (ν : FinEmb K p)
    (J : ℤ) (c : ℝ)
    (all : ∀ (g : Mesh p) (P : WPrism ν J),
      g.Coupon P (x.world ⟨p,v⟩) k h f (r - g.err*c)) :
    Pays x.ctx v 0 (.exact h (digit p k ∘ (stave b ∘ f)))
      (Nat.card (L × ι) * k * (ell p * h) - r) := by

  intro z
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have d : 0 < 1 + (Nat.card (L × ι) * (k : ℝ)) * (ell p * h + 1) + |c| := by
    have := ell_pos p; positivity
  obtain ⟨g,ge⟩ := Mesh.fine p (div_pos hε d)
  obtain ⟨P,pe⟩ := PrismAPI.fine ν J _ (div_pos hε d)
  have a := absorb (ell_pos p).le (by positivity) hs g.err_pos.le ge pe.le
    (g.price b x hs (all g P) z)
  rwa [div_mul_cancel₀ _ d.ne'] at a

end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
