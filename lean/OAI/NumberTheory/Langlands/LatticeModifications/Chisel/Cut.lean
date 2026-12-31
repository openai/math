module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Joint
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Residue

/-!
# Grid bound across the turn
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

structure Cut (X : Plinth v k) (β : I → ℝ) (c : ℝ) {i : I}
    (x : ((v i).quake k).Loupe X.reading) (z : S.clock.Osc → ℝ) (η g : ℝ)
    (d : S.clock.Osc → ℝ)
    (point : Plinth.Index S → Option (((v i).quake k).Loupe X.reading)) : Prop where
  rooted : d ∈ X.cone ∧
    ∀ n, ∃ r ∈ point n, r.shell (X.base + d) ⊆ X.tower β z i
  bound {f : ((v i).quake k).Pair → ℝ} : Priced X.reading c f →
    ∀ {cap lo : ℝ} {hi : S.clock.Osc → ℝ},
      g * mark X β c f x z ≤ cap →
      lo ≤ mark X β c f x (dip z η) →
      (∀ j, hi j ≤ mark X β c f x (rise z η j)) →
    ∀ {w : S.clock.Osc → ℝ} {r s : ℝ} {u : S.clock.Osc → Finset ℕ} {a : ℝ},
      w ∈ X.cone → 0 < r → 0 < s → (∀ j, 0 < (u j).card ∧ w j / (u j).card ≤ β i * s) →
      (∀ n, (∀ j, n j ∈ u j) → ∀ t ∈ point n, ∀ y ∈ t.shell (X.base + d + r • w), a ≤ f y) →
      a ≤ cap + slack cap lo hi * (1 + r*s/η)

private lemma transmit {m mi mt cap E t η β r s : ℝ}
    (hm : m ≤ cap) (hmt : mt ≤ m + E * t / (β * η))
    (hi : m ≤ mi) (hm' : m ≤ mt)
    (ht : 0 < t) (hη : 0 < η) (hp : 0 < β)
    (hr : 0 < r) (hs : 0 < s) (small : t ≤ β*η) :
    mt + (mt-mi)*r/(t/(β*s)) ≤ cap + E*(1+r*s/η) := by
  have hE : 0 ≤ E := by
    by_contra! h
    exact (add_lt_of_neg_right (a := m) (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos h ht) (mul_pos hp hη))).not_ge (hm'.trans hmt)
  have hE' : E*t/(β*η) ≤ E :=
    (div_le_iff₀ (mul_pos hp hη)).mpr (mul_le_mul_of_nonneg_left small hE)
  calc
    _ ≤ (cap+E) + (E*t/(β*η))*r/(t/(β*s)) :=
      add_le_add (hmt.trans (add_le_add hm hE'))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr.le)
          (by positivity))
    _ = _ := by field_simp; ring

theorem Day.cut (h : Day X β c i x) (kit : Slope.Kit) (hz : CanRise X.cone z η)
    {g : ℝ} (hg : 1 < g) : ∃ d point, Cut X β c x z η g d point := by
  obtain ⟨b,d,t,T,J⟩ := h.joint kit hz hg
  have bd : b ≤ d := by
    rw [J.depth]
    exact le_add_of_nonneg_right (fun j => by simpa using J.pos.le)
  have hd := J.box _ bd le_rfl
  have hb := h.home (J.box _ le_rfl bd)
  have hD := h.home hd
  obtain ⟨W,rfl,hband,hc⟩ := h.sound.cover T hD
  obtain ⟨u,hu,hu'⟩ := Slope.exists_residues (Grain p)
  obtain ⟨child,comb⟩ := Slope.Pit.Window.exists_comb hband
    (hc.strict_step (fun j => (J.tick j).scale)) hc.full ⟨u,fun n => (hu n).le,hu'⟩
  refine ⟨d,fun n => some (child n),
    ⟨hd,fun n => ⟨_,rfl,(comb.root n).subset.trans
      ((W.x.antitone_shell (add_le_add le_rfl bd)).trans J.shell)⟩⟩,?_⟩
  intro f hf cap lo hi hc' hlo hhi w r s q a hw hr hs hq ha
  obtain ⟨G,hG⟩ := comb.restrict q (fun j => (hq j).1)
  have hp := mul_pos h.pos hs
  let τ := t / (β i * s)
  have hτ : 0 < τ := div_pos J.pos hp
  let dir := fun j => w j / (q j).card
  have he : (fun j => (q j).card * dir j) = w := by
    funext j
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (hq j).1).ne'
  have hp' : 0 ≤ dir := fun j => div_nonneg (X.goodCone.pos hw j).le (by positivity)
  have hl : b ≤ d - τ • dir := by
    rw [J.depth, add_sub_assoc]
    apply le_add_of_nonneg_right
    rw [sub_nonneg]
    intro j
    simpa only [τ,dir,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
      div_mul_cancel₀ _ hp.ne'] using mul_le_mul_of_nonneg_left (hq j).2 hτ.le
  have hin : X.base + d - τ • dir ∈ (pit X c i).D := by
    rw [add_sub_assoc]
    exact h.home (J.box _ hl (sub_le_self _ (smul_nonneg hτ.le hp')))
  have hout : X.base + d + r • w ∈ (pit X c i).D := by
    rw [add_assoc]
    exact h.home (cone_join hd hw hr)
  obtain ⟨m,hm⟩ := (kit (hf.regular h.sound)).grid W (hf.compare W hc (lo_mem hband))
    hc.full hband G dir hp' hr hτ (by rw [he]; exact hout) hin
  obtain ⟨n,hn,e⟩ := hG m
  rw [he,e] at hm
  obtain ⟨h₁,h₂⟩ := J.estimate hf hc' hlo hhi
  exact ((pit X c i).le_value hout (ha n hn _ rfl)).trans (hm.trans
    (transmit h₁ h₂
      ((pit X c i).value_mono hf.bdd W.x hb hin (by rw [add_sub_assoc]; gcongr))
      ((pit X c i).value_mono hf.bdd W.x hb hD (add_le_add le_rfl bd))
      J.pos hz.pos h.pos hr hs J.small))

structure Polish (U : UFrame I) (X : Plinth v k) (β : I → ℝ) (c : ℝ)
    (z : S.clock.Osc → ℝ) (η : ℝ) (g : I → ℝ) (G : X.Grille) : Prop where
  rise : CanRise X.cone z η
  gt (i : I) : 1 < g i
  lim : Tendsto g U.f (𝓝 1)
  cut : ∀ᶠ i in U.f, ∃ x, Day X β c i x ∧
    Cut X β c x z η (g i) (G.turn i) (G.point i)

lemma Polish.rooted {g} {G} (h : Polish U X β c z η g G) :
    G.Rooted U β z := by
  filter_upwards [h.cut] with i hi
  obtain ⟨x,_,hc⟩ := hi
  exact hc.rooted

theorem Driver.polish [U.CI] (hd : Driver U X β c) (kit : Slope.Kit)
    (hz : CanRise X.cone z η) :
    ∃ g G, Polish U X β c z η g G := by
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  obtain ⟨a,_,ha,ha'⟩ := exists_seq_strictAnti_tendsto (1:ℝ)
  have hc : ∀ᶠ i in U.f, ∃ d point x, Day X β c i x ∧
      Cut X β c x z η (a (n i)) d point := by
    filter_upwards [hd] with i hi
    obtain ⟨x,h⟩ := hi
    obtain ⟨d,pt,hpt⟩ := h.cut kit hz (ha (n i))
    exact ⟨d,pt,x,h,hpt⟩
  obtain ⟨d,hd⟩ := U.eventually_exists.mp hc
  obtain ⟨pt,hpt⟩ := U.eventually_exists.mp hd
  exact ⟨a ∘ n,⟨d,pt⟩,hz,fun i => ha (n i),ha'.comp hn,hpt⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
