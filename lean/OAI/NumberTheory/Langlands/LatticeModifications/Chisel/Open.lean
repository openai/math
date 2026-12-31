module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Cut

/-!
# Grid opening
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology Crystal
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {v : I → Venue l y} {k : ℕ} {X : Plinth v k}

variable {β : I → ℝ} {c : ℝ} {i : I} {x : ((v i).quake k).Loupe X.reading}
    {z z' : S.clock.Osc → ℝ} {η : ℝ} {D : X.Regions → ℝ → Prop}

private lemma slack_plan {α : Type} [Fintype α] {cap lo term r a η : ℝ} {hi : α → ℝ}
    (h : cap + slack cap lo hi * (1 + r*a⁻¹/η) < term) :
    ∃ s > a⁻¹, ∃ ε > 0, cap + slack cap (lo-ε) (fun j => hi j - ε) *
      (1 + r*s/η) < term - ε := by
  let f := fun e => cap + slack cap (lo-e) (fun j => hi j - e) * (1 + r*(a⁻¹+e)/η)
  have hc : Continuous f := by
    unfold f slack
    fun_prop
  have h0 : f 0 < term - 0 := by simpa [f] using h
  have h₁ : ∀ᶠ e in 𝓝[>] (0:ℝ), f e < term - e :=
    (hc.continuousWithinAt.eventually_lt
      (continuous_const.sub continuous_id).continuousWithinAt h0)
  obtain ⟨e,he,he'⟩ := (eventually_mem_nhdsWithin.and h₁).exists
  exact ⟨_,lt_add_of_pos_right _ he,e,he,he'⟩

variable {w : I → S.clock.Osc → ℝ}
  {g : I → ℝ} {G : X.Grille} {r a : ℝ} {q₀ : I → S.clock.Osc → Finset ℕ}
  (P : Polish U X β c z η g G)
  (hw : ∀ᶠ i in U.f, w i ∈ X.cone) (ha : 0 < a)
  (hq : Plinth.Grille.Size U β w q₀ a)

include hw ha hq

lemma size_large {s : ℝ} (hs : a⁻¹ < s) :
    ∀ᶠ i in U.f, ∀ j, 0 < (q₀ i j).card ∧ w i j / (q₀ i j).card ≤ β i * s := by
  have hpos := (inv_pos.mpr ha).trans hs
  have hs' : s⁻¹ < a := (inv_lt_comm₀ hpos ha).mpr hs
  apply eventually_all.mpr
  intro j
  filter_upwards [hw,(hq j).eventually (lt_mem_nhds hs')] with i hw he
  have hp := X.goodCone.pos hw j
  have he := (lt_div_iff₀ hp).mp he
  have hc : 0 < (q₀ i j).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at he
    exact (mul_pos (inv_pos.mpr hpos) hp).not_gt he
  refine ⟨hc,(div_le_iff₀ (Nat.cast_pos.mpr hc)).mpr ?_⟩
  exact ((inv_mul_lt_iff₀ hpos).mp he).le.trans (by apply le_of_eq; ring)

include P

lemma Polish.test (adv : Advised U X β c D) (hr : 0 < r)
    {cap lo term : ℝ} {hi : S.clock.Osc → ℝ}
    (h : cap + slack cap lo hi * (1 + r*a⁻¹/η) < term)
    (hlo : D (X.tower β (dip z η)) lo)
    (hhi : ∀ j, D (X.tower β (Crystal.rise z η j)) (hi j))
    (ht : D (G.teeth w q₀ r) term) :
    D (X.tower β z) cap := by
  obtain ⟨s,hs,ε,hε,h⟩ := slack_plan h
  have hs' := (inv_pos.mpr ha).trans hs
  obtain ⟨H,hh⟩ := ((((Set.finite_range hi).insert cap).insert lo).insert term).bddAbove
  simp only [mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_range] at hh
  obtain ⟨ht',hl',hc',hu'⟩ := hh
  obtain ⟨f,o⟩ := adv H
  apply (o.truth (permit_tower P.rise.center) hc').mpr
  intro b hb
  have hcap : ∀ᶠ i in U.f, g i * b < cap :=
    (P.lim.mul_const b).eventually (gt_mem_nhds (by simpa using hb : 1 * b < cap))
  have low := (o.truth (permit_tower P.rise.lower) hl').mp hlo _
    (sub_lt_self _ hε)
  have high := eventually_all.mpr fun j =>
    (o.truth (permit_tower (P.rise.upper j)) (hu' j)).mp (hhi j) _
      (sub_lt_self _ hε)
  have teeth := (o.truth (permit_teeth P.rooted P.rise.center hw q₀ hr.le)
    ht').mp ht _ (sub_lt_self _ hε)
  filter_upwards [o.priced, low, high, teeth, mist_snd.eventually P.cut,
      mist_snd.eventually hcap, mist_snd.eventually hw,
      mist_snd.eventually (size_large hw ha hq hs)]
    with k hf hlo hhi hteeth hcut hcap hw hq
  obtain ⟨x,hd,hcut⟩ := hcut
  apply (hd.floor hf P.rise.center).mpr
  by_contra! he
  exact h.not_ge (hcut.bound hf
    ((mul_le_mul_of_nonneg_left he.le (zero_lt_one.trans (P.gt _)).le).trans hcap.le)
    ((hd.floor hf P.rise.lower).mp hlo)
    (fun j => (hd.floor hf (P.rise.upper j)).mp (hhi j)) hw hr hs' hq
    (fun n hn T hT y hy => hteeth y ⟨n,hn,T,hT,hy⟩))

theorem Polish.opens (adv : Advised U X β c D) :
    Opens z η a (D <| X.tower β ·) (fun r => D (G.teeth w q₀ r)) := by
  intro γ u B δ r t _ _ _ _ hr h _ hu hl ht
  refine P.test hw ha hq adv hr ?_ hl hu ht
  refine lt_of_eq_of_lt ?_ h
  have hp := P.rise.pos
  simp only [slack, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ← Finset.mul_sum]
  field_simp
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
