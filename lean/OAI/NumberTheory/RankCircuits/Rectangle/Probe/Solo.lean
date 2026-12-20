module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Value
public import OAI.NumberTheory.RankCircuits.Analytic.Local

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

variable {F : Type} [Field F] [NumberField F] {G : Setup F S}
  {C : Ctx G.flow} {v : FinEmb F p}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
open Module Analytic Sharp

def solo (f : α → 𝓞 K) : α → Unit → 𝓞 K := fun a _ => f a

variable {D : P.Pane} {w : World S p α} {E : Frame S} {c : Band}
  {f : α → 𝓞 K}

omit [IsGalois ℚ K] in
lemma solo_box {x y : P.T}
    (slab : D.slab ≤ box x y) {n : ℕ} (vol : mult x y = P.q ^ n)
    (waveform : ∃ a b, wave w E c f = P.overMap _ x * a + P.overMap _ y * b) :
    Value D w E c (solo f) (n * P.μ) := by
  refine ⟨lanes Unit (box x y), lanes_mono Unit slab, ?_, ?_⟩
  · obtain ⟨a,b,h⟩ := waveform
    have e : waves w E c (solo f) =
        a • (P.overMap _ ∘ fun _ => x) + b • (P.overMap _ ∘ fun _ => y) := by
      funext
      exact h.trans (congrArg₂ _ (mul_comm ..) (mul_comm ..))
    rw [e]
    exact add_mem
      (Submodule.smul_mem _ a (extend_of (mem_lanes.mpr fun _ => box_left _ _)))
      (Submodule.smul_mem _ b (extend_of (mem_lanes.mpr fun _ => box_right _ _)))

  · have e : lanes Unit (⊤ : Ideal P.T) = ⊤ := Submodule.pi_top _
    rw [← e]
    rw [P.len_lanes,P.len_pow vol]; simp

omit [IsGalois ℚ K] in
lemma solo_zero :
    Value D w E c (solo f) 0 := by
  rw [show (0:ℝ) = (0:ℕ) * P.μ by simp]
  refine solo_box (x := 0) (y := 1) (fun _ _ => box_of_dvd_right _ (one_dvd _))
    (by rw [mult_one, pow_zero]) ⟨0,wave w E c f,?_⟩
  simp


lemma solo_limit [PrismAPI] [Flow.Laws G.flow] [Probing G]
    (x : Desk G α) {h : ℝ} (hs : 0 ≤ h) (f : α → 𝓞 K)
    (ν : FinEmb K p) (J : ℤ) (loss : ℝ) {k : ℕ} {r : ℝ}
    (all : ∀ (g : Mesh p) (P : WPrism ν J),
      g.Coupon P (x.world ⟨p,v⟩) k h (solo f) (r - g.err*loss)) :
    Local.AddBound x ⟨p,v⟩ k h f (finrank ℚ K * k * (ell p * h) - r) := by
  have pay := Mesh.limit (RingOfIntegers.basis K) x hs ν J loss all
  rw [Nat.card_prod, Nat.card_unique, one_mul,
    ← finrank_eq_nat_card_basis (RingOfIntegers.basis K), RingOfIntegers.rank] at pay
  let t : Sheet S p α := Test.exact h (Local.mod (p.val^k) ∘ f)
  have pay' := pay.smaller (a := t) (by
    apply Test.exact_le.mpr
    intro _ _ ag
    have e := ag.eq le_rfl
    funext i
    exact congrFun e ((),i))
  intro z
  have zpay := pay' z
  rw [zero_add] at zpay
  exact zpay
end OAI.NumberTheory.RankCircuits.WPrism
