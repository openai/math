module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Contact
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Stack
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Lag
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Single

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

variable {L : Type} [Fintype L] {A : L → Band} {B : Band}
  {m : L → ℕ} {n k : ℕ} {s : ℝ} {x : Desk G α}
  {ι : L → K →+* F} {κ : K →+* F} {f y : α → 𝓞 K} {Q : L → Finset ℕ}

lemma active_multi
    (ui : Unram K p)
    (sep : Pairwise (fun j l => (A j).b < (A l).a ∨ (A l).b < (A j).a))
    (low : ∀ j, PowerTag (ι j) (A j) (m j) x f) (high : PowerTag κ B n x y)
    (hk : k = n + ∑ j, m j) (hs : 0 ≤ s) (big : k*ell p ≤ s*B.a)
    (pos : ∀ j, ∀ q ∈ Q j, 0 < q)
    (hit : ∀ j, ∀ q ∈ Q j, ∀ a : 𝓞 K, ‖v (κ a) - v (ι j a) ^ (p.val ^ q)‖ < 1)
    (b : B.b ≤ rho p J) (P : WPrism (v.comp κ) J)
    (g : Mesh p) (E : Frame S) {i : g.Tile} (ia : i ∈ g.active B) :
    Value ((g.scanner P E k s).pane i) (x.world ⟨p,v⟩) E (g.cell i) (solo (f-y))
      (n * ell p / rho p (g.lap B i) * ∑ j ∈ g.hooks B A Q i, (m j : ℝ)) := by
  let t := g.hooks B A Q i
  let z : Shift J := ⟨g.lap B i,(Mesh.lap_at ia).bound b⟩
  let highNode : Node K J := (z,1)
  have active : g.At B i z.val := Mesh.lap_at ia
  have lowNode (j : t) : ∃ d : Node K J, g.At (A j) i d.1.val ∧
      color (v.comp κ) d = v.comp (ι j) ∧ P.c highNode d = P.e z := by
    obtain ⟨q,mq,lo⟩ := g.hooked j.prop
    obtain ⟨σ,e⟩ := hasColor (v.comp κ) (v.comp (ι j))
    let d : Node K J := (⟨z.val - q, (sub_le_self _ (by positivity)).trans z.prop⟩,σ)
    change color (v.comp κ) d = _ at e
    refine ⟨d,lo,e, P.contact_one ui d z (pos _ q mq) (sub_add_cancel ..).symm ?_⟩
    rw [e]
    exact hit j q mq
  choose φ inside eq contact using lowNode
  have inj : Function.Injective φ := by
    intro j l e
    by_contra ne
    have a := inside j
    have d := inside l
    rw [e] at a
    exact (sep (fun h => ne (Subtype.ext h))).elim (fun h => (a.sep d h.le).false)
      (fun h => (d.sep a h.le).false)
  have val : (((P.e z * n * ∑ j : t, m j : ℕ) : ℝ) * P.μ) =
      n * ell p / rho p (g.lap B i) * ∑ j ∈ t, (m j : ℝ) := by
    push_cast
    rw [mul_div_assoc, ← P.e_rate z, (show Finset.univ = t.attach from rfl), Finset.sum_attach t (fun j => (m j : ℝ))]
    ring
  rw [← val]
  refine value_stack highNode φ inj contact ?_ ?_
    (fun j => at_tag v x _ (inside j) E (low j) (eq j))
    (at_tag v x _ active E high (RingHom.ext fun _ => rfl))
  · change n + ∑ j : t, m j ≤ k
    rw [hk,(show Finset.univ = t.attach from rfl), Finset.sum_attach t m]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) n
  · change P.e z * k ≤ g.depth P s i
    have mul : (k * (P.e z:ℝ)) * P.μ ≤ (g.depth P s i) * P.μ := calc
      _ = k * ell p / rho p z.val := by rw [mul_assoc,P.e_rate,mul_div_assoc]
      _ ≤ s * (g.cell i).a := by
        rw [div_le_iff₀ (rho_pos ..),mul_assoc,mul_comm (g.cell i).a]
        exact big.trans (mul_le_mul_of_nonneg_left active.left.le hs)
      _ ≤ (g.cell i).b * s := (mul_comm ..).le.trans
        (mul_le_mul_of_nonneg_right (g.cell i).lt.le hs)
      _ ≤ _ := g.depth_fit ..
    rw [mul_comm]
    exact_mod_cast (le_of_mul_le_mul_right mul P.μ_pos)


variable [PrismAPI] [Flow.Laws G.flow] [Probing G]

lemma multi_rebate (slim : ∀ j, Slim p (A j)) (slim' : Slim p B)
    (ui : Unram K p)
    (sep : Pairwise (fun j l => (A j).b < (A l).a ∨ (A l).b < (A j).a))
    (low : ∀ j, PowerTag (ι j) (A j) (m j) x f) (high : PowerTag κ B n x y)
    (hk : k = n + ∑ j, m j) (hs : 0 ≤ s) (big : k*ell p ≤ s*B.a)
    (pos : ∀ j, ∀ q ∈ Q j, 0 < q)
    (hit : ∀ j, ∀ q ∈ Q j, ∀ a : 𝓞 K, ‖v (κ a) - v (ι j a) ^ (p.val ^ q)‖ < 1) :
    Local.AddBound x ⟨p,v⟩ k s (f-y)
      (s * (finrank ℚ K * k * ell p) - n * ell p *
        ∑ j, (m j : ℝ) * ∑ q ∈ Q j, (A j).overlapMu B ((p.val : ℝ)^q)) := by
  obtain ⟨J,b⟩ := rho_high p B.b
  rw [mul_comm s, mul_assoc _ (ell p) s]
  apply solo_limit x hs (f-y) (v.comp κ) J
    (n * ell p * ∑ j, (m j : ℝ) * ∑ _q ∈ Q j, (2/B.a))
  intro g P
  let E := Classical.ofNonempty (α := Frame S)
  refine solo_coupon g E (g.active B) _
    (fun i a => active_multi ui sep low high hk hs big pos hit b P g E a) ?_
  rw [mul_left_comm g.err, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (g.gathered A slim slim' Q m)
    (mul_nonneg (by positivity) (ell_pos _).le)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => le_of_eq ?_)
  rw [Mesh.dropWeight]
  ring


/-- The finite rebates needed to calibrate Sharp. -/
theorem rebates : Rebates G where
  rebate _ _ _ _ _ ui v :=
    { tag := fun x _ slim _ _ _ tag _ h small =>
        tag_rebate v x (slim_two _ slim) tag h.le small.le
      multi := fun _ _ _ slim sl sep _ _ _ _ _ _ _ low high _ hk _ h big _ pos hit =>
        multi_rebate (fun j => slim_two _ (slim j)) (slim_two _ sl)
          ui sep low high hk h.le big.le pos hit }
end OAI.NumberTheory.RankCircuits.WPrism
