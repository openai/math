module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Inlet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ColWall
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Credit
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCall

/-!
# Spill to covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith BS
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} [Compatible R] {H : Axes R} {k : ℕ} {J : Type} {X : Reg R}

private def zone (s : Shoal) {ι : Type} (p center : ι → ℂ) :=
  ∀ a, dist (p a) (center a) ≤ 1000/s.m

private lemma major_zone {ι : Type} {s : Shoal} {pos : J → ι → ℂ}
    {f : J → BS X} (h : Halo s pos f) (center : ι → ℂ) :
    ∃ g : BS X, g.Capped 1 ∧ g.mean ≤ s.η ∧
      ∀ j, zone s (pos j) center → (f j).s ≤ g.s := by
  apply h.major {j | zone s (pos j) center}
  intro j hj l hl a
  calc
    _ ≤ dist (pos j a) (center a) + dist (pos l a) (center a) := dist_triangle_right ..
    _ ≤ 1000/s.m + 1000/s.m := add_le_add (hj a) (hl a)
    _ = _ := by ring

namespace Inlet
variable (u : Inlet H k) {s : Shoal} {A e c : ℝ} {d : ℕ}

private lemma general {Y : Reg R} (h : s.Room d A e c)
    (w : ∀ i, Wall (u.p i) Y.b)
    (center : ∀ i, (w i).Block → Fin d → ℂ)
    (mass : ∀ i, (1 - d * (2*s.m/A)) * Y.b.rank ≤ (w i).mass)
    (pos : u.I → J → Fin d → ℂ)
    (f : J → u.I → BS X)
    (halo : ∀ i, Halo s (pos i) (fun j => f j i)) :
    ∃ y : BS (Y ⊗ᵣ X), y.mean ≤ c ∧ ∀ (j : J) (p : Y.Cut) (a), a ≤ s.jet d A e →
      Loads w (fun i r => zone s (pos i j) (center i r)) p a →
        Spill y p (u.mixer.put (f j)) := by
  choose g hg mean dom using fun i r => major_zone (halo i) (center i r)
  have := h.warm
  obtain ⟨y,hy,spill⟩ := u.valid.projects (A := Y) w g (d*(2*s.m/A)) _
    h.ok.1 h.ok.2 (by positivity) mass hg mean
  refine ⟨y.addConst (s.jet d A e), ?_, ?_⟩
  · rw [mean_addConst]
    exact (add_le_add_left hy _).trans h.total
  intro j p a ha l t
  have k := spill (f j) (fun i => (halo i).cap j) _
    (fun i r => dom i r j) p a l t
  refine ⟨?_, fun ht => k.2.lower (by linarith [h.cheap])⟩
  rw [addConst_s, Score.ge_addConst]
  exact k.1.trans (y.s.ge_antitone (by linarith))

lemma spill (h : s.Room 1 A e c) (z : J → DyadRoot.grid k) (f : J → u.I → BS X)
    (halo : ∀ i, Halo s (fun j (_ : Fin 1) => u.pos i (z j)) (fun j => f j i)) :
    ∃ y : BS (u.dock h.warm ⊗ᵣ X), y.mean ≤ c ∧ ∀ j t, 0 ≤ t → t ≤ e →
      Spill y (reset H A (z j) t) (u.mixer.put (f j)) := by
  obtain ⟨w, center, m, l⟩ := u.arc A s.m h.tall h.wide
  obtain ⟨y,hy,o⟩ := u.general (Y := u.dock h.warm) h w (fun i r _ => center i r)
    (fun i => Eq.trans_le (by
      change _ * (H A).E.rank = _
      rw [(u.law h.warm).rank, Nat.cast_one, one_mul, sub_mul, one_mul,
        div_mul_cancel₀ _ h.warm.ne']) (m i)) _ f halo
  refine ⟨y,hy,fun j t ht he => o j _ (spray A t s.b) ?_ ?_⟩
  · rw [spray,Shoal.jet,Nat.cast_one,one_mul]
    gcongr
    exact h.zoom
  · unfold zone
    simp only [forall_const]
    exact l _ _ _ ht (he.trans h.deep) h.zoom h.fine

@[implicit_reducible] def field (h : 0 < A) (d : ℕ) : Reg R :=
  ⟨canvas (H A).E d,canvas_alive (u.dock h).alive _⟩

private lemma field_mass (h : s.Room d A e c) (i)
    (w : Wall (u.p i) (H A).E) (hw : A - 2*s.m ≤ w.mass) :
    (1 - d * (2*s.m/A)) * (u.field h.warm d).b.rank ≤ (w.canvasWall d).mass := by
  unfold field
  dsimp only
  rw [canvas_rank,(u.law h.warm).rank, Wall.canvas_mass]
  have := h.warm
  have e : 2*s.m/A ≤ 1 := (div_le_one h.warm).mpr h.wide
  calc
    _ ≤ (1 - 2*s.m/A)^d * A^d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [sub_eq_add_neg,mul_neg] using one_add_mul_le_pow
        (a := -(2*s.m/A)) (by linarith) d
    _ = (A-2*s.m)^d := by
      rw [← mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ h.warm.ne']
    _ ≤ _ := pow_le_pow_left₀ (sub_nonneg.mpr h.wide) hw d

lemma spillMany (h : s.Room d A e c) (z : J → Fin d → DyadRoot.grid k)
    (f : J → u.I → BS X)
    (halo : ∀ i, Halo s (fun j a => u.pos i (z j a)) (fun j => f j i)) :
    ∃ y : BS (u.field h.warm d ⊗ᵣ X), y.mean ≤ c ∧
      ∀ j (t : Fin d → ℝ), (∀ a, 0 ≤ t a) → ∑ a, t a ≤ e →
        Spill y (colBox fun a => reset H A (z j a) (t a)) (u.mixer.put (f j)) := by
  obtain ⟨w, center, m, l⟩ := u.arc A s.m h.tall h.wide
  obtain ⟨y,hy,o⟩ := u.general (Y := u.field h.warm d) h (fun i => (w i).canvasWall d)
    (fun i r a => center i ((w i).block r a)) (fun i => u.field_mass h i _ (m i)) _ f halo
  refine ⟨y,hy,fun j t ht he => o j _ (∑ a, spray A (t a) s.b) ?_ ?_⟩
  · unfold Shoal.jet spray
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    gcongr
    exact h.zoom
  · have e' a : t a ≤ e :=
      (Finset.single_le_sum (f := t) (fun b _ => ht b) (Finset.mem_univ a)).trans he
    exact canvas_loads w _ _ _ (fun a => l (z j a) _ _ (ht a) ((e' a).trans h.deep) h.zoom h.fine)

end Inlet
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
