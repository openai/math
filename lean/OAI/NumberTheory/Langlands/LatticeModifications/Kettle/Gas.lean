module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pump

/-!
Uniform gas rate schedule. A unit of valid width over each burner pays for its aperture fees at rate ρ.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

open Ordnance Filter Canteen
variable {R : Roster} {S : Shape R} {A : Ordnance S} {F : FieldOver R.toGround}
  {I K : Type} [Fintype I] {b : I → Wall.Badge S R.home}

def Gas (A : Ordnance S) (b : I → Wall.Badge S R.home) (c r : ℝ) : Prop :=
  ∃ (z : ℝ) (ρ : I → ℝ), 0 < z ∧ Fintype.card I * z ≤ c ∧ (∀ i, r ≤ z * ρ i) ∧
    (A.Armed → ∀ᶠ X : A.Rig in atTop, ∀ i, X.Spigot (b i) (ρ i))

lemma gas [PumpAPI S] (b : I → Wall.Badge S R.home) {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ A, Gas A b c r := by
  let n : ℝ := Fintype.card I
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let z := c / (n+1)
  have hz : 0 < z := by unfold z; positivity
  choose ρ hp hr using fun i => PumpAPI.spigot (b i).coast
  have h : ∀ᶠ r : ℝ in nhds 0, ∀ i, r ≤ z * ρ i :=
    eventually_all.mpr fun i => ge_mem_nhds (mul_pos hz (hp i))
  obtain ⟨r,hpos,h⟩ := (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0) |>
    eventually_mem_set.mpr |>.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,hpos,fun A => ⟨z,ρ,hz,?_,h,fun ha =>
    eventually_all.mpr (fun i => hr i ha rfl)⟩⟩
  change n * (c/(n+1)) ≤ c
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < n+1)]
  linarith

structure Pipe (b : I → Wall.Badge S R.home) (X : A.Rig) (K : Type) where
  flow : I → Snack K → VDivR X.farm.param

namespace Pipe
variable {X : A.Rig} (p : Pipe b X K)

def bill (w : S.Panel → ℝ) : Invoice X.farm K :=
  ⟨w, fun a => ∑ i, p.flow i a⟩

structure Seal (s : ∀ i, Stripe (b i) A.D) (g : I → Serving A.D S F K)
    (t : unitBall F.K) (κ c H : ℝ) where
  r : ℝ
  z : ℝ
  ρ : I → ℝ
  pos : 0 < z
  sum : Fintype.card I * z ≤ c
  rate (i) : r ≤ z * ρ i
  armed : A.Armed
  active : A.Active (Scene.residual S F) t
  nonneg : 0 ≤ κ
  ceiling : 0 ≤ H
  serve (i) : (g i).Prepared t A.depth κ r H (b i) (s i).good
  mask (i d) : (∃ j ∈ (b i).stabilizer, MulOpposite.op j • d ∈ (s i).good) →
    (s i).mask d = 1
  orchard : Orchard b X.O.level
  spigot (i) : X.Spigot (b i) (ρ i)
  pump (i a) : X.Pumped ((g i).axle a) (p.flow i a)

end Pipe

theorem Gas.hot [PumpAPI S] [Fintype K]
    {κ c H r : ℝ} {s : ∀ i, Stripe (b i) A.D}
    {t : unitBall F.K} {g : I → Serving A.D S F K}
    (h : Gas A b c r) (ha : A.Armed) (ha' : A.Active (Scene.residual S F) t)
    (hs : ∀ i, (g i).Prepared t A.depth κ r H (b i) (s i).good)
    (hm : ∀ i d, (∃ j ∈ (b i).stabilizer, MulOpposite.op j • d ∈ (s i).good) →
      (s i).mask d = 1) (hk : 0 ≤ κ) (hH : 0 ≤ H) :
    ∀ᶠ X : A.Rig in atTop, Orchard b X.O.level →
      ∃ p : Pipe b X K, Nonempty (p.Seal s g t κ c H) := by
  obtain ⟨z,ρ,hz,hc,hr,h⟩ := h
  have h' : ∀ᶠ X : A.Rig in atTop, ∀ i a, ∃ d, X.Pumped ((g i).axle a) d := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun a =>
      PumpAPI.pumped ha ((hs i).good a) ⟨F,t,_,_,(hs i).weather a⟩)
  filter_upwards [h ha, h'] with X hx hx' ho
  choose d hd using hx'
  exact ⟨⟨d⟩, ⟨⟨r,z,ρ,hz,hc,hr,ha,ha',hk,hH,hs,hm,ho,hx,hd⟩⟩⟩

namespace Pipe.Seal
variable {X : A.Rig} {p : Pipe b X K}
  {s : ∀ i, Stripe (b i) A.D} {g : I → Serving A.D S F K}
  {t : unitBall F.K} {κ c H : ℝ} {w : S.Panel → ℝ}
  (h : p.Seal s g t κ c H)
include h

lemma drip (i a) : X.Drip (b i) (p.flow i a) := by
  rw [← (h.serve i).badge a]
  exact (h.pump i a).toDrip

lemma read (i a) (x : (Scene.residual S F).Strings) (d) :
    X.M.read X.r t x d (p.flow i a) = (g i).price x d a :=
  (h.pump i a).read h.active ((h.serve i).weather a)
    ((h.serve i).weather a).self x d

lemma weak_one (i) (k : K) (a : Kind) :
    h.z • X.farm.hrz S.principal - X.farm.cl (p.flow i (k,a)) ∈ X.farm.special.gd.weak := by
  refine (h.spigot i).zone_scaled h.active (h.drip ..) h.pos ?_
  intro x d
  rw [h.read]
  refine (((h.serve i).sweet x d).le k a).trans (((h.serve i).well x d k).trans ?_)
  exact mul_le_mul_of_nonneg_right (h.rate i) (lighthouse_nonneg ..)

lemma weak (hw : S.ValidWidth (w - c • S.principal)) (k : K) (a : Kind) :
    X.farm.hrz w - X.farm.cl ((p.bill w).div (k,a)) ∈ X.farm.special.gd.weak := by
  let R₀ := X.farm.special.gd.weak
  have h₀ := h.armed.width X hw
  have h₁ := h.armed.width X (Shape.valid_principal S)
  have hi : (∑ i, (h.z • X.farm.hrz S.principal - X.farm.cl (p.flow i (k,a)))) ∈ R₀ :=
    sum_mem (fun i _ => h.weak_one i k a)
  have hh := add_mem (add_mem h₀ (R₀.smul_mem (sub_nonneg.mpr h.sum) h₁)) hi
  simp only [map_sub, map_smul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    sub_smul, mul_smul, Nat.cast_smul_eq_nsmul, ← add_sub_assoc, sub_add_cancel,
    ← map_sum] at hh
  exact hh

lemma apart (a : X.farm.param.Touch) {i j}
    (hi : a.center ∈ X.arbor (b i)) (hj : a.center ∈ X.arbor (b j)) : i = j :=
  by_contra fun e => Set.disjoint_left.mp (h.orchard.apart e) hi hj

lemma eval_single (a : X.farm.param.Touch) {i} (hi : a.center ∈ X.arbor (b i)) (x) :
    a.eval ((p.bill w).div x) = a.eval (p.flow i x) := by
  simp only [bill, map_sum]
  exact Fintype.sum_eq_single i (fun j ne =>
    (h.drip j x).vanish a (fun hj => ne (h.apart a hj hi)))

lemma eval_zero (a : X.farm.param.Touch) (ha : ∀ i, a.center ∉ X.arbor (b i)) (x) :
    a.eval ((p.bill w).div x) = 0 := by
  simp only [bill, map_sum]
  exact Finset.sum_eq_zero fun i _ => (h.drip i x).vanish a (ha i)

/-- Closed constraints on normalized fees inherit from all servings. -/
lemma inheritClosed (a : X.farm.param.Touch) (Z : Set (Snack K → ℝ))
    (hc : IsClosed Z) (hz : 0 ∈ Z) (hs : ∀ i x d, (g i).price x d ∈ Z) :
    (fun x => A.depth * a.eval ((p.bill w).div x)) ∈ Z := by
  by_cases ha : ∀ i, a.center ∉ X.arbor (b i)
  · simp only [h.eval_zero a ha, mul_zero]
    exact hz
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  simp only [h.eval_single a hi]
  have ct : Continuous (fun u : VDivR X.farm.param → ℝ => fun x => u (p.flow i x)) :=
    continuous_pi (fun x => continuous_apply _)
  refine closure_minimal ?_ (hc.preimage ct) ((h.spigot i).reflect h.active a hi)
  rintro _ ⟨y,d,rfl⟩
  simp only [Set.mem_preimage, h.read]
  exact hs i y d

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Pipe.Seal
