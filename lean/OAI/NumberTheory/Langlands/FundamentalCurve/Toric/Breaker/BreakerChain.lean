module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Breaker.BreakerNet
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCall
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Clean
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Finite chaining
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Breaker
open ArithmeticIntersections Arith BS

variable {R : Arith} [Compatible R]
variable {X : Reg R} {I J : Type} {d k : ℕ}

private lemma roof_step [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (f : I → BS X) (g : J → BS X) (t c : ℝ)
    (calls : ∀ j, ∃ i, (f i).call (g j) t ≤ c) :
    (roof g).mean ≤ (roof f).mean + t + Fintype.card J * c := by
  choose i hi using calls
  let f' j := f (i j)
  have a := call_roof f' g t
  rw [call,mean_addConst] at a
  replace a := a.trans (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hi j))
  rw [Finset.card_univ,nsmul_eq_mul] at a
  have b : (roof f').mean ≤ (roof f).mean :=
    mean_mono (roof_le.mpr (fun j => le_roof f (i j)))
  refine (mean_mono (le_sup_right (a := (roof f').addConst t))).trans ?_
  linarith

private lemma roof_start [Fintype I] [Nonempty I] [Subsingleton I] (f : I → BS X)
    (h : ∀ i, (f i).mean = 0) : (roof f).mean = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [show f = fun _ => f i from funext fun j => congrArg f (Subsingleton.elim j i), roof_const]
  exact h i

private lemma roof_cap [Fintype I] [Nonempty I] (f : I → BS X)
    (h : ∀ i, (f i).Capped 1) : (roof f).Capped 1 := by
  simp only [capped_iff] at h ⊢
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨(h i).1.trans (le_roof f i), roof_le.mpr (fun j => (h j).2)⟩

variable {s : Shoal} {b : ℝ} {pos : J → Fin d → ℂ} {f : J → BS X}

private lemma chain [Nonempty J] (h : Budget s b d)
    (sep : Spaced pos k)
    (cap : ∀ x, (f x).Capped 1)
    (mean : ∀ x, (f x).mean = 0)
    (edges : Edges s b k pos f)
    (near : ∀ x y a, dist (pos x a) (pos y a) ≤ 2000/s.m) :
    ∃ g, Capped g 1 ∧ g.mean ≤ s.η ∧ ∀ x, f x ≤ g := by
  choose r hr using net pos h.tall near
  let g (j : ℕ) (i) := f (r j i)
  have bound (j) (hj : j ≤ k+1) : (roof (g j)).mean + 4 * strike b j ≤ 1/b^4 := by
    induction j with
    | zero =>
      have := boxes_start d
      rw [roof_start _ (fun i => mean _)]
      growth unfold [strike] [h.big]
    | succ j ih =>
      have t : 2 * strike b (j+1) = strike b j := by
        unfold strike; rw [pow_succ]; ring
      have step := roof_step (g j) (g (j+1)) (strike b j) (cost b j) (fun u => by
        obtain ⟨i,e⟩ := hr j (r _ u)
        exact ⟨i,edges j (by omega) _ _ e⟩)
      linarith [ih (by omega),h.count j]
  refine ⟨roof (g (k+1)), roof_cap _ (fun i => cap _),
    (le_add_of_nonneg_right ?_).trans ((bound _ le_rfl).trans h.grant), fun x => ?_⟩
  · unfold strike; positivity
  obtain ⟨i,e⟩ := hr (k+1) x
  rw [← sep (r _ i) x (fun a => by grw [e a]; exact last_span h.tall k)]
  exact le_roof (g _) i

lemma Budget.halo (h : Budget s b d) (sep : Spaced pos k)
    (cap : ∀ x, (f x).Capped 1)
    (mean : ∀ x, (f x).mean = 0)
    (edges : Edges s b k pos f) :
    Halo s pos f := by
  refine ⟨cap, fun t near => ?_⟩
  rcases isEmpty_or_nonempty t with e | e
  · exact ⟨0,capped_zero.mono zero_le_one,by rw [mean_zero]; exact le_trans (by positivity) h.grant,
      fun x hx => isEmptyElim (⟨x,hx⟩ : t)⟩
  obtain ⟨g,c,m,l⟩ := chain (pos := fun x : t => pos x) h
    (fun _ _ v => Subtype.ext (sep _ _ v))
    (fun x => cap x) (fun x => mean x)
    (fun j hj x y => edges j hj x y)
    (fun x y => near x x.property y y.property)
  exact ⟨g,c,m,fun x hx => l ⟨x,hx⟩⟩

end Breaker
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
