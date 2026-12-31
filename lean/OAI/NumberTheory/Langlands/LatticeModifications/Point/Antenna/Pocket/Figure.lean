module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Curl
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Skid

/-!
# Figure skating

Short gallery indexed essentially by points in far layers times cards.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


namespace Antenna.Pocket

variable [GenericKit.{0}]
  {a : Antenna S B b f t} {θ α μ : ℝ}
  (p : a.Pocket θ α μ)
  {client : Client b D} {H : ℝ}
  (A : a.Arena client H)
  (r : ℝ)

def Loaded (s : Skating S f D m θ α) : Prop :=
  s.rink = A.r m ∧
  p.Qualified client A.K r s ∧
  s.skater.proj.hire.RawFits s.skater.proj.g

structure Routine (G : Gallery S f (D.shelf m)) : Prop where
  loads : ∀ q ∈ G, ∃ s, p.Loaded A r s ∧ q = s.request
  none : ∃ s, p.Loaded A r s ∧ s.request ∈ G ∧ s.diag = none
  some : ∀ x ∈ A.K, ∀ c ∈ p.cards, ∃ s,
    p.Loaded A r s ∧ s.request ∈ G ∧ s.card = c ∧
      ∃ z ∈ s.diag, z⁻¹ * x ∈ S.chart.cube (A.r m).r


open scoped Classical in
def Stocked (client : Client b D) (r : ℝ) : Prop :=
  ∀ᶠ m in comap Micro.M atTop, ∀ c ∈ insert 0 p.cards, ∃ g : c.Curl D m, g.Ready client r

private lemma draw (face : D.f ⊆ f) (stock : p.Stocked client r)
    (few : ∀ᶠ m in comap Micro.M atTop, (Fintype.card (D.shelf m).Leaf:ℝ) ≤ m.lg^10) :
    ∀ᶠ m in comap Micro.M atTop, ∃ G : Gallery S f (D.shelf m),
      (G.card:ℝ) ≤ 1 + p.cards.card * (A.N * pot m.M 0.0001) ∧ p.Routine A r G := by
  classical
  filter_upwards [stock,few,A.works,
    rawCap_top.eventually_ge_atTop (D.W+p.L),rawCap_top.eventually_ge_atTop (A.N+p.L)]
    with m curls few ar mass count
  let R := A.r m
  obtain ⟨works,N,-⟩ := ar
  have ready (c : Snowcard S) (hc : c ∈ insert 0 p.cards) (diag)
      (hz : diag = none → c = 0) (hd : ∀ x ∈ diag, x ∈ A.K ∧ c ∈ p.cards) :
      ∃ s, p.Loaded (m := m) A r s ∧ s.card = c ∧ s.diag = diag := by
    obtain ⟨g,hg⟩ := curls c hc
    let s : Skating S f D m θ α := ⟨face,R,c,g,diag,hz⟩
    have h : p.Qualified client A.K r s := ⟨hg,works,hd⟩
    exact ⟨s,⟨rfl,h,h.sound.rawFits few mass (N.symm ▸ count)⟩,rfl,rfl⟩
  obtain ⟨s₀,hs₀,-,hz⟩ := ready 0 (by simp) none (fun _ => rfl) (by simp)
  let T := ↥p.cards × (Σ y, ↥(R.layer y))
  have opt (u : T) : ∃ s, p.Loaded (m := m) A r s ∧ s.card = u.1 ∧ s.diag = some u.2.2.val := by
    refine ready _ (Finset.mem_insert_of_mem u.1.prop) _ (by simp) ?_
    simp only [Option.mem_some_iff]
    rintro _ rfl
    exact ⟨works.sub _ u.2.2.prop, u.1.prop⟩
  choose pick load card diag using opt
  let G : Gallery S f (D.shelf m) :=
    insert s₀.request (Finset.univ.image fun u => (pick u).request)
  refine ⟨G,?_,?_,⟨s₀,hs₀,Finset.mem_insert_self ..,hz⟩,?_⟩
  · calc
      _ ≤ 1 + (Fintype.card T:ℝ) := by
        rw [add_comm]
        exact_mod_cast (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _)
      _ = 1 + p.cards.card * ∑ y, ((R.layer y).card:ℝ) := by simp [T, Fintype.card_sigma]
      _ ≤ _ := by
        gcongr
        rw [← N]
        exact (Finset.sum_le_sum (fun y _ => works.count y)).trans (by simp)
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨s₀,hs₀,rfl⟩
    · obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨_,load u,rfl⟩
  · intro x hx c hc
    obtain ⟨y,z,hz,close⟩ := works.cover x hx
    let u : T := (⟨_,hc⟩, ⟨y,z,hz⟩)
    exact ⟨_,load u, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)),card u,z,
      diag u,close⟩

omit [GenericKit] in
open Real in
private lemma thinPot (C N : ℝ) :
    Tendsto (fun m => (1 + C * (N * pot m.M 0.0001)) * Rates.super m)
      (comap Micro.M atTop) (𝓝 0) := by
  have late : Tendsto Micro.M (comap Micro.M atTop) atTop := tendsto_comap
  have one : Tendsto Rates.super (comap Micro.M atTop) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.001)).comp late))
  have drop : Tendsto (fun m => m.M ^ (0.0001:ℝ) - m.M ^ (0.001:ℝ)) (comap Micro.M atTop) atBot := by
    have hi : Tendsto (fun m => m.M ^ (0.0001:ℝ)) (comap Micro.M atTop) atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp late
    have hi' : Tendsto (fun m => m.M ^ (0.0009:ℝ)) (comap Micro.M atTop) atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp late
    refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp hi)
    filter_upwards [hi'.eventually_ge_atTop 2,late.eventually_gt_atTop 0] with m hm m0
    rw [show (0.001:ℝ) = 0.0001 + 0.0009 by norm_num, rpow_add m0]
    simp only [Function.comp_apply]
    nlinarith [rpow_nonneg m0.le (0.0001:ℝ)]
  have two : Tendsto (fun m => pot m.M 0.0001 * Rates.super m) (comap Micro.M atTop) (𝓝 0) := by
    simpa only [Function.comp_def,pot,Rates.super,exp_sub,div_eq_mul_inv] using
      (tendsto_exp_atBot.comp drop)
  simpa only [add_mul, one_mul, mul_assoc, mul_zero, add_zero] using
    one.add ((two.const_mul N).const_mul C)

def Spins (G : Show S f D) : Prop :=
  ∀ᶠ m in comap Micro.M atTop, p.Routine A r (G m)

lemma spins (face : D.f ⊆ f) (stock : p.Stocked client r)
    (few : ∀ᶠ m in comap Micro.M atTop, (Fintype.card (D.shelf m).Leaf:ℝ) ≤ m.lg^10) :
    ∃ G : Show S f D, G.Thin ∧ p.Spins A r G := by
  classical
  let P (m) (G : Gallery S f (D.shelf m)) :=
    (G.card:ℝ) ≤ 1 + p.cards.card * (A.N * pot m.M 0.0001) ∧ p.Routine A r G
  choose! G good using fun m (h : ∃ G, P m G) => h
  have h := (p.draw A r face stock few).mono (q := fun m => P m (G m)) good
  exact ⟨G, tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (thinPot p.cards.card A.N)
      (.of_forall fun m => mul_nonneg (by positivity) (super_pos m).le)
      (h.mono fun m hm => mul_le_mul_of_nonneg_right hm.1 (super_pos m).le),
    h.mono fun _ hm => hm.2⟩

variable {A p r} {G : Show S f D}

lemma Spins.fits (z : ℝ) (h : p.Spins A r G) : Show.Fits B t G z := by
  filter_upwards [h, tendsto_comap.eventually_ge_atTop z] with m spin big q hq
  obtain ⟨s,⟨-,-,fit⟩,rfl⟩ := spin.loads q hq
  exact ⟨big,fit⟩

variable [VelocityKit.{0}] [HaveTrajectory] [FeedbackKit] [AgencyAPI]
  {a' : Antenna S B b f t}

variable (A p r) in
lemma glides (matchup : a.Matched a') (air : a'.Airspace)
    (loss : a'.lossFloor air ≤ H)
    (back : a'.Backed) (wear : a'.s.Wears D) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∀ᶠ i in a'.s.U.f, ∀ c, a'.On i c →
      ∀ s, p.Loaded A r s → a'.Glide wear c client s.skater air A.K n p.L := by
  obtain ⟨n,le,good⟩ :=
    a'.glide_often air back (A.shelter.matched matchup) wear n₀
  refine ⟨n,le,?_⟩
  filter_upwards [good,(a'.late wear).eventually A.works] with i glide works c on s load
  refine glide c on load.2.1.sound load.2.2 ?_ ?_
  · rw [show s.skater.rink = _ from load.1]
    exact loss.trans works.2.2.1
  · rw [show s.skater.rink = _ from load.1]
    exact works.2.2.2.1

lemma Spins.guards [NegativeAPI] (law : PerBeam S)
    (matchup : a.Matched a') (air : a'.Airspace)
    (loss : a'.lossFloor air ≤ H)
    (back : a'.Backed) (wear : a'.s.Wears D)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hr : θ * Real.exp r < 1)
    (spins : p.Spins A r G) :
    a'.Guards G := by
  obtain ⟨n,-,gl⟩ := p.glides A r matchup air loss back wear 0
  obtain ⟨ε,c₀,sk⟩ := a'.skid_often wear hθ.1 hθ.2 hr p.pos p.L
  apply guards_of_shields
  filter_upwards [gl,sk,(a'.late wear).eventually spins,(a'.late wear).eventually A.works]
    with i glide skid spins works c on q hq
  obtain ⟨s,load,rfl⟩ := spins.loads q hq
  refine (skid s.skater ?_ ?_).shields (glide c on s load) law
  · rw [← matchup.span, ← matchup.yaw]
    exact load.2.1.insured
  · rw [show s.skater.rink = _ from load.1]
    exact works.2.2.2.2

end Antenna.Pocket
end OAI.NumberTheory.Langlands.LatticeModifications.Point
