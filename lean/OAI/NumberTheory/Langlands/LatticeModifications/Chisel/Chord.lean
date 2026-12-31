module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Driver
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Interpolation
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


lemma cone_radial {α : Type} {K : Set (α → ℝ)} (hk : GoodCone K) {v : (α → ℝ) → ℝ}
    (hc : ConcaveOn ℝ K v) (hv : ∀ z ∈ K, 0 ≤ v z) {z : α → ℝ} (hz : z ∈ K)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t * v z ≤ v (t • z) := by
  have lim : Tendsto (fun a => a * v z) (𝓝[<] t) (𝓝 (t * v z)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT ht] with a ha
  have h : 0 < 1 - a := sub_pos.mpr (ha.2.trans_le ht')
  have he := hk.smul_mem (div_pos (sub_pos.mpr ha.2) h) hz
  calc
    _ ≤ a • v z + (1-a) • v (((t-a)/(1-a)) • z) :=
      le_add_of_nonneg_right (mul_nonneg h.le (hv _ he))
    _ ≤ _ := by
      simpa only [smul_smul, mul_div_cancel₀ _ h.ne', ← add_smul, add_sub_cancel]
        using hc.2 hz he ha.1.le h.le (add_sub_cancel _ _)

abbrev pit (X : Plinth v k) (c : ℝ) (i : I) := lot ((v i).quake k) X.reading c

abbrev mark (X : Plinth v k) (β : I → ℝ) (c : ℝ) {i : I}
    (f : ((v i).quake k).Pair → ℝ) (x : ((v i).quake k).Loupe X.reading)
    (z : S.clock.Osc → ℝ) :=
  (pit X c i).value f x (level X β i z)

namespace Day
variable {f : ((v i).quake k).Pair → ℝ} (h : Day X β c i x)
    (kit : Slope.Kit) (hf : Priced X.reading c f)

include h hf

lemma mono : MonotoneOn (mark X β c f x) X.cone :=
  fun _ hz _ hz' he =>
    (pit X c i).value_mono hf.bdd x (h.level_mem hz) (h.level_mem hz')
      (add_le_add le_rfl (smul_le_smul_of_nonneg_left he h.pos.le))

include kit

lemma concave : ConcaveOn ℝ X.cone (mark X β c f x) := by
  refine ⟨X.goodCone.convex, ?_⟩
  intro a ha b hb r s hr hs e
  unfold mark
  rw [show level X β i (r • a + s • b) =
    r • level X β i a + s • level X β i b from by
      simp only [level, smul_add]
      rw [add_add_add_comm (r • _), Convex.combo_self e,
        smul_comm r (β i), smul_comm s (β i)]]
  exact ((kit (hf.regular h.sound)).concave x).2
    (h.level_mem ha) (h.level_mem hb) hr hs e

lemma radial (hz : z ∈ X.cone) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t * mark X β c f x z ≤ mark X β c f x (t • z) :=
  cone_radial X.goodCone (h.concave kit hf)
    (fun _ he => hf.valued (h.level_mem he)) hz ht ht'

lemma cost (hz : z ∈ X.cone) (hz' : z' ∈ X.cone) {d : ℝ}
    (hd : 1 < d) (he : z' ≤ d • z) :
    mark X β c f x z' ≤ d * mark X β c f x z := by
  have hp : 0 < d := zero_lt_one.trans hd
  have hm := X.goodCone.smul_mem hp hz
  refine (h.mono hf hz' hm he).trans ((inv_mul_le_iff₀ hp).mp ?_)
  simpa only [inv_smul_smul₀ hp.ne'] using h.radial kit hf hm (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hd.le)

end Day

lemma mix {R R' R'' : X.Regions} (adv : Advised U X β c D) (p : Permit U X β R)
    (p' : Permit U X β R') (p'' : Permit U X β R'') {a b h h' h'' : ℝ}
    (e : a + b = 1) (hh : D R h)
    (hh' : D R' h') (hh'' : h'' ≤ a*h + b*h')
    (point : ∀ᶠ i in U.f, ∀ {f : ((v i).quake k).Pair → ℝ},
      Priced X.reading c f → ∀ {m m' : ℝ},
      (∀ y ∈ R i, m ≤ f y) → (∀ y ∈ R' i, m' ≤ f y) →
      ∀ y ∈ R'' i, a*m + b*m' ≤ f y) :
    D R'' h'' := by
  obtain ⟨f,o⟩ := adv (max (max h h') h'')
  apply (o.truth p'' (le_max_right ..)).mpr
  intro d hd
  let ε := a*h + b*h' - d
  have he : 0 < ε := sub_pos.mpr (hd.trans_le hh'')
  filter_upwards [o.priced, mist_snd.eventually point,
    (o.truth p (le_max_of_le_left (le_max_left ..))).mp hh _ (sub_lt_self _ he),
    (o.truth p' (le_max_of_le_left (le_max_right ..))).mp hh' _ (sub_lt_self _ he)]
    with t hf ht hr hr' y hy
  refine le_trans ?_ (ht hf hr hr' y hy)
  dsimp [ε]
  apply le_of_eq
  linear_combination (a*h+b*h'-d)*e

theorem Driver.gate (hd : Driver U X β c) (kit : Slope.Kit) (adv : Advised U X β c D) :
    Gate X.cone (fun z => D (X.tower β z)) where
  chord hz hz' hh hh' ha hb e := by
    have ht := X.goodCone.convex hz hz' ha hb e
    apply mix adv (permit_tower hz) (permit_tower hz') (permit_tower ht) e hh hh' le_rfl
    filter_upwards [hd] with i hi f hf m m' hm hm'
    obtain ⟨x,h⟩ := hi
    exact (h.floor hf ht).mpr ((add_le_add
      (mul_le_mul_of_nonneg_left ((h.floor hf hz).mp hm) ha)
      (mul_le_mul_of_nonneg_left ((h.floor hf hz').mp hm') hb)).trans
      ((h.concave kit hf).2 hz hz' ha hb e))
  radial {z m t} hz ht ht' hh := by
    obtain ⟨f,o⟩ := adv (max m (t*m))
    have hm := X.goodCone.smul_mem ht hz
    apply (o.truth (permit_tower hm) (le_max_right ..)).mpr
    intro d he
    filter_upwards [o.priced, mist_snd.eventually hd,
      (o.truth (permit_tower hz) (le_max_left ..)).mp hh _ ((inv_mul_lt_iff₀ ht).mpr he)]
      with u hf hu hr
    obtain ⟨x,h⟩ := hu
    exact (h.floor hf hm).mpr (((inv_mul_le_iff₀ ht).mp
      ((h.floor hf hz).mp hr)).trans (h.radial kit hf hz ht ht'))

lemma cone_join {z w : S.clock.Osc → ℝ} (hz : z ∈ X.cone)
    (hw : w ∈ X.cone) {a : ℝ} (ha : 0 < a) : z + a • w ∈ X.cone := by
  have h := X.goodCone.convex hz (X.goodCone.smul_mem ha hw)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [← smul_add] at h
  simpa only [inv_smul_smul₀ (by norm_num : (1/2:ℝ) ≠ 0)] using
    X.goodCone.smul_mem (by norm_num : 0 < (1/2:ℝ)⁻¹) h

theorem Driver.reaches (hd : Driver U X β c) (kit : Slope.Kit) (adv : Advised U X β c D)
    {G : X.Grille} (hg : G.Rooted U β z) (hz : z ∈ X.cone)
    {w} (hw : ∀ᶠ i in U.f, w i ∈ X.cone) (n) :
    Reaches (D (X.tower β z)) (fun R => D (G.arm w n R)) := by
  intro R r B b b' hr hrs _ _ hb hB ht
  have hR := hr.trans hrs
  refine mix adv (permit_tower hz) (permit_arm hg hz hw n hR.le) (permit_arm hg hz hw n hr.le)
    (sub_add_cancel 1 (r/R)) hB ht (by linarith) ?_
  filter_upwards [hd, hg, hw] with i hday hg hw f hf m m' h₁ h₂ y hy
  obtain ⟨x,h⟩ := hday
  obtain ⟨t,ht,hsub⟩ := hg.2 (n i)
  obtain ⟨t',ht',hy⟩ := hy
  cases Option.some.inj (ht.symm.trans ht')
  let d := X.base + G.turn i
  have hz' : d ∈ (pit X c i).D := h.home hg.1
  have hz'' : d + R • w i ∈ (pit X c i).D := by
    simpa only [d,add_assoc] using h.home (cone_join hg.1 hw hR)
  have hm : m ≤ (pit X c i).value f t d :=
    (pit X c i).le_value hz' fun _ he => h₁ _ (hsub he)
  have hm' : m' ≤ (pit X c i).value f t (d + R • w i) :=
    (pit X c i).le_value hz'' fun _ he => h₂ _ ⟨t,ht,he⟩
  have hp := (div_pos hr hR).le
  have hq := sub_nonneg.mpr ((div_lt_one hR).mpr hrs).le
  refine (add_le_add (mul_le_mul_of_nonneg_left hm hq)
    (mul_le_mul_of_nonneg_left hm' hp)).trans
    ((((kit (hf.regular h.sound)).concave t).2 hz' hz'' hq hp (sub_add_cancel ..)).trans ?_)
  rw [smul_add _ d, ← add_assoc, Convex.combo_self (sub_add_cancel ..),
    smul_smul, div_mul_cancel₀ _ hR.ne']
  exact (pit X c i).value_le hf.bdd hy

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
