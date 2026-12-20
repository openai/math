module
public import OAI.NumberTheory.ShaFiniteness.Green.World
public import OAI.NumberTheory.ShaFiniteness.Green.Defined
public import OAI.NumberTheory.RankCircuits.EC.Ratio
public import OAI.NumberTheory.RankCircuits.EC.Metric

/-!
# Multiplicative local Green function

Conventions at the origin, parallelogram defect, and base change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

open Real

variable (E : Geo) (w : World)

@[simp] lemma green_zero : green E w 0 = 1 := ite_eq_left rfl

lemma green_of_ne {P} (h : P ≠ 0) : green E w P = E.delta w P := ite_eq_right h

@[simp] lemma green_neg (P) : green E w (-P) = green E w P := by
  rcases eq_or_ne P 0 with rfl|h
  · rw [neg_zero]
  rw [green_of_ne E w (neg_ne_zero.mpr h), green_of_ne E w h, E.delta_neg]

@[mist_rule rhs] lemma green_pos (P) : 0 < green E w P := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  · rw [green_of_ne E w h]; exact E.delta_pos w h

lemma green_le (P) : green E w P ≤ E.slack w := by
  rcases eq_or_ne P 0 with rfl|h
  · rw [green_zero]; exact E.one_le_slack _
  · rw [green_of_ne E w h]; exact E.delta_le ..

lemma v_lead (x) :
    w.v (E.T.lead x) = green E w (pr x) * exp (E.logN w (pr x)) := by
  rcases eq_or_ne (pr x) 0 with h|h
  · rw [E.T.lead_of_period h, w.v_eps h, h]; simp
  · rw [E.T.lead_of_ne h, E.metric, green_of_ne E w h]

def chordLift (x y) :=
  E.T.lead (x+y) * E.T.lead (x-y) / (E.T.lead x ^ 2 * E.T.lead y ^ 2)

/-- Parallelogram defect for green, in the leading-coefficient chart. -/
def chord (P Q : Pt) : ℂ := chordLift E P.up Q.up

@[simp] lemma chord_ne (P Q) : chord E P Q ≠ 0 := by simp [chord,chordLift]

private lemma chordMatch (g : AutC) (x y : E.Match g) :
    g (chordLift E (E.first x) (E.first y)) = chordLift E (E.second x) (E.second y) := by
  unfold chordLift
  simp only [← map_add, ← map_sub, map_div₀, map_mul, map_pow, E.lead_ratio]
  rw [mul_mul_mul_comm, E.ratio_parallelogram]
  mon_eq

lemma chord_pr (x y) :
    chord E (pr x) (pr y) =
      E.T.lead (x+y) * E.T.lead (x-y) / (E.T.lead x ^ 2 * E.T.lead y ^ 2) :=
  chordMatch E 1 ⟨((pr x).up,x),(E.auto_one _).trans (pr_up _)⟩
    ⟨((pr y).up,y),(E.auto_one _).trans (pr_up _)⟩

lemma map_chord (g : AutC) (P Q) :
    g (chord E P Q) = chord E (E.auto g P) (E.auto g Q) := by
  refine chordMatch E g ⟨(P.up,(E.auto g P).up),?_⟩ ⟨(Q.up,(E.auto g Q).up),?_⟩ <;>
    change E.auto g (pr _) = pr _ <;> simp

lemma chord_mem {K : Amb} {P Q} (hp : P ∈ Defined E K) (hq : Q ∈ Defined E K) :
    chord E P Q ∈ K :=
  mem_iff_fixed.mpr fun g hg => by rw [map_chord,hp g hg,hq g hg]

lemma green_chord (P Q) :
    green E w (P+Q) * green E w (P-Q) =
    w.v (chord E P Q) * green E w P ^ 2 * green E w Q ^ 2 := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  obtain ⟨y,rfl⟩ := pr_surjective Q
  simp only [chord_pr, map_div₀, map_mul, map_pow, v_lead, map_add, map_sub]
  mist only [E.quadratic w (pr x) (pr y)]

lemma log_green_chord (P Q) :
    log (green E w (P+Q)) + log (green E w (P-Q)) =
    log (w.v (chord E P Q)) + 2 * (log (green E w P) + log (green E w Q)) := by
  mist only [green_chord E w P Q]

lemma green_xy (P) :
    let z := green E w P ^ 2 * max 1 (w.v (E.T.x P))
    z ≤ E.slack w ∧ 1 ≤ E.slack w * z := by
  rcases eq_or_ne P 0 with rfl|h
  · simpa using E.one_le_slack w
  · rw [green_of_ne E w h]; exact E.delta_x w h

lemma nonpos_of_quadratic {A : Type*} [AddCommGroup A] {f : A → ℝ}
    (hq : Quadratic f) {c : ℝ} (h : ∀ x, f x ≤ c) (x : A) : f x ≤ 0 := by
  by_contra! e
  obtain ⟨n,hn⟩ := exists_nat_gt (c / f x)
  have hn2 : (n:ℝ) ≤ n^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  exact ((div_lt_iff₀ e).mp (hn.trans_le hn2)).not_ge
    (by rw [← hq.nsmul]; exact h _)

variable {E w}

lemma green_transport {w' : World} {g : AutC} {K : Amb}
    (h : ∀ x ∈ K, w'.v (g x) = w.v x) {P} (hp : P ∈ Defined E K) :
    green E w' (E.auto g P) = green E w P := by
  let f (x : Defined E K) := log (green E w' (E.auto g x)) - log (green E w x)
  have hq : Quadratic f := by
    intro x y
    have ht := log_green_chord E w' (E.auto g x) (E.auto g y)
    rw [← map_chord,h _ (chord_mem E x.property y.property)] at ht
    simp only [f, AddSubgroup.coe_add, AddSubgroupClass.coe_sub, map_add, map_sub]
    linarith [log_green_chord E w x y]
  let c := log (E.slack w') + log (E.slack w)
  have bd (x : Defined E K) : f x ≤ c ∧ - f x ≤ c := by
    have ht := green_xy E w' (E.auto g x)
    rw [E.auto_x,h _ (mem_defined.mp x.property).1] at ht
    dsimp [f,c]
    mist only [ht,green_xy E w x]
  have hq' : Quadratic (fun x => - f x) := fun x y => by linarith [hq x y]
  have h₁ := nonpos_of_quadratic hq (fun x => (bd x).1) ⟨P,hp⟩
  have h₂ := nonpos_of_quadratic hq' (fun x => (bd x).2) ⟨P,hp⟩
  dsimp [f] at h₁ h₂
  mist only [h₁,h₂]

lemma green_wact (E : Geo) (w g P) :
    green E (wact w g) P = green E w (E.auto g P) :=
  (green_transport (K := ⊤) (fun _ _ => (v_wact ..).symm)
    (mem_defined.mpr ⟨trivial,trivial⟩)).symm

lemma over_green {K : Amb} {P} (hp : P ∈ Defined E K) :
    Over K (fun w => green E w P) :=
  over_iff.mpr (fun w g hg => by rw [green_wact,hp g hg])

lemma green_congr {w' : World} {K : Amb} (h : ∀ x ∈ K, w.v x = w'.v x)
    {P} (hp : P ∈ Defined E K) :
    green E w P = green E w' P := by
  simpa using green_transport (g := 1) h hp

lemma delta_wact (E : Geo) (w g P) :
    E.delta (wact w g) P = E.delta w (E.auto g P) := by
  rcases eq_or_ne P 0 with rfl|h
  · simp
  simpa [green, h] using green_wact E w g P

lemma over_delta {K : Amb} {P} (hp : P ∈ Defined E K) :
    Over K (fun w => E.delta w P) :=
  over_iff.mpr (fun w g hg => by rw [delta_wact,hp g hg])

lemma rho_fin_transport {w' : World} [Mist.Ultra w'.v] [Mist.Ultra w.v] (g : AutC)
    (P) (h : w'.v (g (E.T.x P)) = w.v (E.T.x P)) :
    E.rho w' (E.auto g P) = E.rho w P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  have hr := E.rho_x w' (show E.auto g P ≠ 0 by simpa)
  rw [E.auto_x,h] at hr
  mist only [hr,E.rho_x w hp]

lemma rho_wact (E : Geo) (w g P) :
    E.rho (wact w g) P = E.rho w (E.auto g P) := by
  cases w with
  | inf e =>
    change ‖E.auto (e*g) P‖ = _
    rw [E.auto_mul,E.rho_inf]
  | fin e =>
    exact (rho_fin_transport (w := .fin (g.trans e)) g P rfl).symm

lemma over_rho {K : Amb} {P} (hp : P ∈ Defined E K) :
    Over K (fun w => E.rho w P) :=
  over_iff.mpr (fun w g hg => by rw [rho_wact,hp g hg])

end OAI.NumberTheory.ShaFiniteness
