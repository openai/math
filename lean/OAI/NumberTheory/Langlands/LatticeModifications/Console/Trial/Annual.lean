module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Normalize
import OAI.NumberTheory.Langlands.LatticeModifications.Console.Live
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Row dichotomy in normalized units
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac
open Supply

variable {B : Bench} {W : Heart} {R : Graded B.N Grade} {e : B.Eye W}

namespace Trial

variable [GenerationAPI] (S : Screen R e)
variable {n : ℕ} (T : Trial n)
variable {s : Scale} {m : Marker} {F : Face} {K : Kit}
variable {z : Grade}

def shotCells (N : ℕ) : S.H.C :=
  bipro fun j : Fin n × Fin N => S.jack (T.v j.1)

/-- Normalized clearing-versus-blocking dichotomy for an annual trial.
Every numerical input is dimensionless; in particular, the required
number N of columns per cell is independent of the raw price of the marker. -/
theorem annual {M u η Bnd : ℝ}
    (rate : T.Rates F K m z s R e M u η)
    (h : Live e) (spread : B.HasSpread) (supply : Spigot.Supply B.rank)
    (hb : 0 ≤ Bnd)
    (budget : ∀ j, Budgeted S (T.v j) (s.unit (T.bank.mark j)) Bnd)
    (hz : S.allowed z) (σ : B.N) (rank : B.rank σ = 1 / s.unit m)
    {ε δ : ℝ} (hd : 0 < δ) (hdη : 2*δ ≤ η) (he : n * (2*δ) ≤ ε/2)
    {N : ℕ} (X : S.H.C)
    (hn : len W.C (S.E (.atom z σ) X) - ε ≤ N * δ) :
    (∃ f : Mor (T.shotCells S N) X, shortfall ((S.E (.atom z σ)).map f) ≤ ε) ∨
    ∃ (src dst : AF S.H.C W.C) (a : AT src dst),
      (src.Exact ∧ ∀ Y, len W.C (src Y) ≤ Bnd * len S.H.C Y) ∧
      (dst.Exact ∧ ∀ Y, len W.C (dst Y) = len W.C (S.E (.atom z σ) Y)) ∧
      ε/2 ≤ shortfall (a.app X) ∧
      ∀ x : Pkt B.N Grade, (∀ b, T.Eligible F K M (x.term b).g) →
        bill (a.app (S.j x)) ≤ load x * u := by
  obtain ⟨w⟩ := h.power
  have ready : Shuttle.Inversion.Ready w :=
    ⟨h.coherent w, h.cover, h.cocover, h.rich, spread, supply⟩
  let t : ∀ j, S.toDisplay.Step w (T.v j) (T.tailGrade j) z :=
    fun j => (S.step w (rate.grade j) (budget j).allowed hz).some
  have pos := s.unit_pos m
  have hN : len W.C (S.slot z X) - ε * s.unit m ≤ N * (δ * s.unit m) := by
    rw [← mul_assoc, ← div_le_iff₀ pos, sub_div, mul_div_cancel_right₀ _ pos.ne']
    rwa [S.normalized w hz σ, rank, one_div_mul_eq_div] at hn
  rcases clear_or_block t ready (T.bank.copies s m) X (mul_pos hd pos)
    (η := η * s.unit m) (by rw [← mul_assoc]; gcongr)
    (by rw [Fintype.card_fin, ← mul_assoc (2:ℝ), ← mul_assoc, mul_div_right_comm]; gcongr)
    hN with ⟨f,hf⟩|⟨p,hp⟩
  · left; exact ⟨f, by
      erw [S.normalized_short w hz σ, rank, one_div_mul_eq_div]
      exact (div_le_iff₀ pos).mpr hf⟩

  · right
    have post := (w.scales σ).exact
    refine ⟨_,_,(row t p).post (w.T.right σ),
      ⟨(stack_exact _ (fun _ => (S.exact _).seq (w.scales _).exact)).seq post,
        T.src_cost w hb budget σ p.src rank p.rank_src⟩,
      ⟨((S.exact _).seq (w.scales _).exact).seq post, fun Y => ?_⟩, ?_, fun x hx => ?_⟩
    · change len W.C ((w.T.right σ) ((w.T.right p.dst) (S.slot z Y))) = _
      rw [S.normalized w hz σ, (w.scales σ).len_mul, (w.scales p.dst).len_mul,
        p.rank_dst, one_mul]
    · change _ ≤ shortfall ((w.T.right σ).map _)
      rw [shortfall_scale (w.scales σ), rank, one_div_mul_eq_div, le_div_iff₀ pos,
        ← mul_div_right_comm]
      exact hp
    · change bill ((w.T.right σ).map _) ≤ _
      rw [bill_scale (w.scales σ), rank, one_div_mul_eq_div, div_le_iff₀ pos, mul_assoc]
      exact quote_pkt t p rate h hz x hx

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.Console
