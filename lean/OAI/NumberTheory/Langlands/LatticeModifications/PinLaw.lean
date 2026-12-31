module

public import OAI.NumberTheory.Langlands.LatticeModifications.SinglePin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wings
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.Tiling
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Attainment
import OAI.NumberTheory.Langlands.LatticeModifications.SoloInk
import OAI.NumberTheory.Langlands.LatticeModifications.Sigma

/-! # Pressure levels inherit the fastest chip level -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
  {r : Station I l y} {A : Badges} {b : Badge}

lemma focal_tier (ok : S.OkLie) (hr : r.Valid U {b}) (n : ℕ) :
    ∃ m ≥ n, ∀ᶠ i in U.f, ∀ x : r.poses {b} i, r.Allows {b} n i x →
      (r.focal b i x).Tier m := by
  obtain ⟨c,hc,cmp⟩ := (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0) |>
    eventually_mem_set.mpr |>.and
      ((ok.chartAt_ok (r.x b).style).toLocal.compact_cube.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m,t⟩ := l.tier_offset n cmp
  refine ⟨max m n,le_max_right _ _,?_⟩
  filter_upwards [((hr.flight.big _ (Finset.mem_singleton_self b)).side_small
    (r.x b)).mono_right nhdsWithin_le_nhds |>.eventually (ge_mem_nhds hc)] with i h x hx
  exact (t _ (hx.tier _) _ ((S.chartAt (r.x b).style).cube_mono h (hx.inside b (by simp)))).mono
    (le_max_left _ _)

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

section
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {q : ∀ i, Vocalist R p (C i)} {P : Reserve}
  {v : Viewport U}

local notation "G" => (f.gears S.chassis)
local notation "cap" => r.capsule (fun i => Vocalist.vox (q i)) G P

def jetty (r : Station I l y) (A : Badges) (n : ℕ) : Set (Σ i, r.poses A i) :=
  {x | r.Quay A n x.1 x.2}

local notation:max "gain" A:arg =>
  Capsule.Earns (cap A) v (jetty r A) (fun i => Schedule.sigma (Station.s r i) A)

lemma rise (ok : S.OkLie) (hw : Fleet.Wings.{0} f l)
    (hq : ∀ i, f.Member (q i)) (hr : r.Valid U A)
    (one : A.slots = {b.slot}) (fast : FastestChip U A r.x (Function.swap r.micro) b)
    (wid : ∀ i, v.width i = 1)
    {h z ε : ℝ} (hh : 0 < h) (he : 0 < ε) (he' : ε < 1)
    (pay : gain {b} h z) :
    gain A h ((1-ε)*z) := by
  classical
  obtain ⟨n,k,e⟩ := pay
  obtain ⟨m,nm,t⟩ := focal_tier ok (hr.singleton fast.1) n
  obtain ⟨cost,_,wing⟩ := hw hr one he he'
  refine ⟨m,cost*k,?_⟩
  filter_upwards [e,t,wing m,v.wide h,hr.flight.top_speed fast]
    with i packed tier w wide speed
  obtain ⟨lots,sub,budget,pay⟩ := packed
  rw [wid,one_mul] at wide
  have ink := r.ink_of_gross G P b i (q i) lots (k := k) (z := z) wide
    (by rw [Station.quota_eq]; exact budget)
    (by simp only [Capsule.item,wid,one_mul,mul_one] at pay; exact pay)
  obtain ⟨big,good,count,earn⟩ := w _ (hq i).has P b fast.1 speed _
    (fun _ hy => by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact tier x (sub x hx).1)
    hh hh.le ink
  refine ⟨big,fun y hy => ⟨(good y hy).1,?_⟩,?_,?_⟩
  · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (good y hy).2
    refine Venue.Pose.Moored.mono ?_ nm
    rintro ⟨j,hj⟩
    obtain rfl : j = b.slot := Finset.mem_singleton.mp (one.subset hj)
    rw [← eq]
    exact (sub x hx).2 ⟨b.slot,Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)⟩
  · rw [Station.quota_eq] at count
    exact count
  · specialize earn _ wide
    dsimp only at earn
    rw [Seed.gross_gap] at earn
    simp only [Capsule.item,wid,one_mul,mul_one]
    exact earn

end

public theorem Fleet.Rigorous.singlePinLaw [Serre.Available.{0}]
    (hf : f.Rigorous) (ok : S.OkLie) (hw : Fleet.Wings.{0} f l) :
    f.SinglePinLaw l := by
  unfold SinglePinLaw
  dsimp only
  intro I U _ y r C _ _ _ _ _ _ _ _ _ D v P A b h k hd
  choose q hq eq using fun i => hf.member (hd i)
  obtain rfl : (fun i => (q i).vox) = D := funext eq
  intro hr one fast wid a d c hc
  apply le_of_forall_lt_imp_le_of_dense
  intro z lt
  have σ := (hr.singleton fast.1).s.sigma
  have earn := Capsule.earns (S := jetty r {b}) a
    (fun _ _ ge _ x => Station.Quay.mono x ge) σ
    (r.s0.sigma_pos _) ((lt_div_iff₀ (r.s0.sigma_pos _)).mp lt)
  have tend : Tendsto (fun ε : ℝ => (1-ε)*z) (𝓝[>] 0) (𝓝 z) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have : Continuous (fun ε : ℝ => (1-ε)*z) := by fun_prop
    simpa using this.tendsto 0
  apply le_of_tendsto tend
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε he
  exact (le_div_iff₀ (r.s0.sigma_pos _)).mpr
    ((rise ok hw hq hr one fast wid hc he.1 he.2 earn).le d hr.s.sigma)

end OAI.NumberTheory.Langlands.LatticeModifications
