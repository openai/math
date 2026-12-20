module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Prefix
public import OAI.NumberTheory.RankCircuits.Sharp.Layout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real NumberField Encoder

variable {K : Type} [Field K] {Ω : Type}

/-- Integral signal as field signal. -/
abbrev liftO (x : Ω → 𝓞 K) (i : Ω) : K := x i

abbrev Watch.oe (w : Watch K Ω) (x : Ω → 𝓞 K) := w.e (liftO x)

variable [NumberField K]

lemma Width.integer {a} {x : Ω → 𝓞 K} (h : ∀ i (σ : Arch K), ‖σ (x i)‖ ≤ exp a) :
    Width .wide a (liftO x) where
  finite := (Embeddings.finite_of_norm_le K ℂ _).subset
    (by rintro _ ⟨i,rfl⟩; exact ⟨(x i).property,h i⟩)
  integral i := ⟨_,rfl⟩
  norm i σ _ := h i σ

/-- Prefix parameters available in each field. -/
structure Crown.Fuel (ϖ : 𝓞 K) where
  C : ℝ
  ready : Sharp.Fuel (.wide (K := K)) C
  W : ℝ
  nonneg : 0 ≤ W
  bound (σ : Arch K) : ‖σ ϖ‖ ≤ exp W

namespace Crown

lemma fuel (ϖ : 𝓞 K) {C} (h : Sharp.Fuel (.wide (K := K)) C) : Nonempty (Fuel ϖ) := by
  obtain ⟨t,ht⟩ := (Set.finite_range (fun σ : Arch K => ‖σ ϖ‖)).bddAbove
  exact ⟨C,h,max t 0,le_max_right ..,fun σ =>
    (ht (Set.mem_range_self σ)).trans (by cash [add_one_le_exp (max t 0)])⟩

namespace Fuel

variable {ϖ : 𝓞 K} (f : Fuel ϖ)

def B := 1000 * budget f.C f.W

omit [NumberField K] in
lemma budget_ok : 1 ≤ budget f.C f.W := by
  cash [f.nonneg,f.ready.big] unfold [budget]

omit [NumberField K] in
lemma big : 1 ≤ f.B := by cash [f.budget_ok] unfold [B]

variable (G : Game K) [G.Live] {m L : ℕ} {g a w : ℝ}
    {x p : Fin L → G.Ω → 𝓞 K}

lemma integral
    (hs : Scale m L a) (hg : 32 ≤ g)
    (hx : ∀ i s (σ : Arch K), ‖σ (x i s)‖ ≤ exp w)
    (hp : ∀ i s (σ : Arch K), ‖σ (p i s)‖ ≤ exp w)
    {t : Fin L → K}
    (factor : ∀ i, ∃ n ≤ L, (ϖ:K)^n * t i ^ m = ϖ ^ i.val) :
    G.Get (g+1) (fun U =>
      ∃ y : G.Ω → 𝓞 K,
        (∀ s (σ : Arch K), ‖σ (y s)‖ ≤
          exp (L*w + budget f.C f.W * L * (g + log L))) ∧
        ∀ v ∈ U, Prefix m g (ϖ:K) t
          (fun i => v.oe (x i)) (fun i => v.oe (p i)) (v.oe y)) := by
  refine (code G (ϖ := (ϖ:K)) (tint := t) f.ready hg hs.lower hs.dyadic
    f.nonneg ?_ (fun i => .integer (hx i)) (fun i => .integer (hp i))).map ?_

  · intro i
    obtain ⟨n,hn,e⟩ := factor i
    refine ⟨_,e,⟨ϖ^n,by simp⟩,?_⟩
    intro σ _
    rw [map_pow,norm_pow]
    calc
      _ ≤ exp f.W ^ n := pow_le_pow_left₀ (norm_nonneg _) (f.bound _) _
      _ = exp (n * f.W) := (exp_nat_mul ..).symm
      _ ≤ _ := exp_le_exp.mpr (by cash [f.nonneg])
  · rintro U ⟨y,hy,h⟩
    have int (s) : ∃ z : 𝓞 K, y s = z := hy.integral s
    choose z e using int
    have eq : y = liftO z := funext e
    subst y
    exact ⟨z, fun s σ => hy.norm s σ trivial,h⟩

omit [NumberField K] in
lemma tint_factor (i : Fin L) : ∃ n ≤ L, (ϖ:K)^n * (tint ϖ m i : K) ^ m = ϖ ^ i.val := by
  unfold tint
  split
  · exact ⟨i.val,i.isLt.le,by simp⟩
  · exact ⟨i.val-m,by omega, by rw [← pow_add, Nat.sub_add_cancel (by omega)]⟩

/-- Precision used for seed encodings. -/
def seedPrecision (ε : ℝ) := 32 - log ε

variable {ε D : ℝ}

lemma seed_big (hε : 0 < ε) (hle : ε ≤ 1) : 32 ≤ seedPrecision ε := by
  lcash unfold [seedPrecision]

lemma seed_small (hε : 0 < ε) (hle : ε ≤ 1) :
    exp (-4*seedPrecision ε) ≤ ε / 100 := by
  lcash unfold [seedPrecision]

/-- Transaction on a lane for the seed gate. -/
lemma seed
    (hs : Scale m L a) (hε : 0 < ε) (hle : ε ≤ 1) (hD : f.B ≤ D)
    (hx : ∀ i s, Cube w (x i s))
    (hp : ∀ i s, Cube w (p i s)) :
    G.Win (0.9 * (L * ε)) (fun U =>
      ∃ y : G.Ω → 𝓞 K,
        (∀ s, Cube (L*w + L * (D * log (2*L/ε))) (y s)) ∧
        ∀ v ∈ U, Prefix m (seedPrecision ε) (ϖ:K) (fun _ => 1)
          (fun i => v.oe (x i)) (fun i => v.oe (p i)) (v.oe y)) := by
  have size {z : 𝓞 K} (h : Cube w z) (σ : Arch K) : ‖σ z‖ ≤ exp w :=
    (norm_le_har (h σ) (h _)).trans (by cash [exp_pos w])
  have hL : 1 ≤ L := hs.pos.trans_le hs.lower

  refine ((f.integral G hs (seed_big hε hle)
    (fun i s => size (hx i s)) (fun i s => size (hp i s))
    (t := fun _ => 1) (fun i => ⟨i.val,i.isLt.le,by simp⟩)).win.weaken
      (by lcash unfold [seedPrecision])).map ?_
  rintro U ⟨y,hy,g⟩
  refine ⟨y,fun s σ => (abs_har_le ..).trans
    ((mul_le_mul_of_nonneg_left (hy s σ) (by cash)).trans ?_),g⟩
  have : seedPrecision ε + log L + 2 ≤ 100 * log (2*L/ε) := by
    lcash unfold [seedPrecision]
  have g0 := seed_big hε hle
  have l := log_nonneg (show 1 ≤ (L:ℝ) by cash)
  have e : (L*w + budget f.C f.W * L * (seedPrecision ε + log L)) + 2 ≤
      L*w + L * (D * log (2*L/ε)) := by
    have e0 : budget f.C f.W * (seedPrecision ε + log L) + 2 ≤ D * log (2*L/ε) := by
      cash only [this,hD,g0,l,f.budget_ok] unfold [B]
    cash only [e0,hL]
  lcash only [e]

end Fuel
end Crown

end OAI.NumberTheory.RankCircuits.Sharp
