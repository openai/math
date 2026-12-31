module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.WindowClock.MaskStable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ClockWorks

/-! # Transfer from a strict stage -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {d : M → Model k P}

variable {B : Stage d} {height : B.Chart → ℝ}

/-- Row-divisible gates yield a stable clock. -/
theorem ClockWorks.stable {c : Clock B.Chart} (hc : B.ClockWorks height c)
    (h₁ : ∀ r p, ∃ n : ℕ, 0 < n ∧ c.r p ∣ B.rowMap r (c.r p) ^ n)
    (h₂ : ∀ r p, ∃ n : ℕ, 0 < n ∧ B.rowMap r (c.r p) ∣ c.r p ^ n)
    (strict : B.Chart → Prop) :
    B.WindowClock height strict c := by
  refine ⟨fun r => hc.row r (h₁ r) (h₂ r), fun I => ?_⟩
  obtain ⟨c',hp,he,hpack⟩ := hc.fresh I
  exact ⟨c',hp,he,fun a w C ha _ => hpack a w C ha⟩

/-- Transfer e.g. along inclusion of a strict substage. -/
theorem WindowClock.map {strict : B.Chart → Prop} {c : Clock B.Chart}
    (hc : B.WindowClock height strict c)
    {N : Type} {d' : N → Model k P} {B' : Stage d'} (f : B.Chart →+* B'.Chart)
    (height' : B'.Chart → ℝ) (strict' : B'.Chart → Prop)
    (row : ∀ r', ∃ r, ∀ x, f (B.rowMap r x) = B'.rowMap r' (f x))
    (lift : ∀ I y, y ∈ B'.word I → strict' y →
      ∃ x ∈ B.word I, strict x ∧ f x = y ∧ height x = height' y) :
    B'.WindowClock height' strict' (c.map f) := by
  refine ⟨fun r' => ?_, fun I => ?_⟩
  · obtain ⟨r,hr⟩ := row r'
    have hp := (hc.row r).map f
    have he : f.comp (B.rowMap r).toRingHom = (B'.rowMap r').toRingHom.comp f :=
      RingHom.ext hr
    rwa [← Clock.map_comp, he, Clock.map_comp] at hp
  · obtain ⟨c',hp,he,hpack⟩ := hc.fresh I
    refine ⟨c'.map f,hp.map f,?_,fun a w C ha hs hw hh => ?_⟩
    · change (fun p => f (c'.r p)) = fun p => f (c.r p)
      rw [he]
    · choose x hx hxs heq hht using fun n => lift I _ (ha n) (hs n)
      have hle n : height (x n) ≤ C * w n := (hht n).trans_le (hh n)
      rw [← show (fun n => f (x n)) = a from funext heq]
      exact (hpack x w C hx hxs hw hle).map f

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
