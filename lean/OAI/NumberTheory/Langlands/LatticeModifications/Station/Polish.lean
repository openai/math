module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Fill
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# From upper and lower budgets to a gem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands Combinatorics.Langlands
open Real Filter _root_.Topology Seed

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

variable (r : Station I l y) (A : Badges) (q : Gears)
  (c : Capsule C (r.poses A))

def wide (i : I) (g : Badge → Offset S.n F) : Prop :=
  ∀ b ∈ A, g b ∈ (S.chartAt (r.x b).style).cube ((r.x b).rim (r.micro i b))

structure Sheen (i : I) (x : r.poses A i) (ε : ℝ)
    (z : Sb (gen (C i) (c.bundle i))) : Prop where
  cost : rk z ≤ (1+ε) * r.cashbox q A c i
  for_offset (g) (h : r.wide A i g) :
    gap (c.cut i {x with offset := g}) z ≤ ε * c.mass i

def Polishable (U : UFrame I) : Prop :=
  ∀ n, ∀ ε > (0 : ℝ), ∀ᶠ i in U.f, ∀ x : r.poses A i, x.Tier n →
    ∃ z, r.Sheen A q c i x ε z

def Settable (o : r.Dots U q A) : Prop :=
  ∀ m n, ∀ᶠ i in U.f, ∀ x : r.poses A i, x.Tier n →
    Fills (fun g : o.dots m i => c.cut i {x with offset := g.1})
      ((1 - (m+1:ℝ)⁻¹/2) * r.cashbox q A c i)

variable {r A q c}

lemma Polishable.choose [U.CI] (hp : r.Polishable A q c U) :
    ∃ Z : ∀ i, r.poses A i → Sb (gen (C i) (c.bundle i)),
      ∀ n, ∀ ε > (0 : ℝ), ∀ᶠ i in U.f, ∀ x, (x : r.poses A i).Tier n →
        r.Sheen A q c i x ε (Z i x) := by
  obtain ⟨t,ht,h⟩ := U.diagonal (fun n => hp n (n+1:ℝ)⁻¹ (by positivity))
  let Z (i : I) (x) := Classical.epsilon (r.Sheen A q c i x (t i+1:ℝ)⁻¹)
  refine ⟨Z, fun n ε he => ?_⟩
  have ht' : Tendsto (fun i => (t i+1:ℝ)⁻¹) U.f (𝓝 0) :=
    ((tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp ht)).inv_tendsto_atTop)
  filter_upwards [h, ht.eventually (eventually_ge_atTop n),
    ht'.eventually (ge_mem_nhds he)] with i hi hn he x hx
  have hZ := Classical.epsilon_spec (hi _ le_rfl x (hx.mono hn))
  exact ⟨hZ.cost.trans (mul_le_mul_of_nonneg_right (by gcongr)
    (cashbox_pos ..).le), fun g hg => (hZ.for_offset g hg).trans
      (mul_le_mul_of_nonneg_right he (c.mass_pos i).le)⟩

section
variable {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
  {X : FB D} {W h : ℝ} {ι : Type*}

private lemma compare (hh : 0 ≤ h) (hw : h ≤ W)
    {s : Finset ι} {x : ι → Sb (gen D X)} {p : ℝ}
    (hf : Fills (fun i : s => x i) p)
    {z : Sb (gen D X)} {δ : ℝ}
    (hz : ∀ i ∈ s, gap (x i) z ≤ δ) :
    gap (genTail W h z) (s.sup fun i => genTail W h (x i)) ≤
      h * (rk z - p + s.card * δ) := by
  let Y := s.sup fun i => genTail W h (x i)
  have hy : p * h ≤ rk Y := by
    rcases hh.eq_or_lt with he | he
    · rw [← he,mul_zero]
      exact rk_nonneg _
    refine (hf h he).trans ?_
    refine ((len D).sb_push_monic (monic_up X hw) _).ge.trans ?_
    change rk ((up X hw).push _) ≤ rk Y
    apply rk_mono
    rw [Mor.push_le_iff]
    refine Finset.sup_le fun i _ => ?_
    rw [← Mor.push_le_iff, ← genTail_of_le hw]
    exact Finset.le_sup (f := fun i => genTail W h (x i)) i.2
  have htail z : rk (genTail W h z) = h * rk (z : Sb (gen D X)) := by
    rw [rk_genTail_of_le hw,max_eq_left hh]
  have hgap : gap Y (genTail W h z) ≤ s.card * (h * δ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (gap_sup_left ..).trans (Finset.sum_le_sum ?_)
    intro i hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hz i hi) hh)
    rw [gap,gap, mul_sub, ← htail, ← htail]
    exact sub_le_sub_left (rk_mono (le_inf
      (genTail_mono W h inf_le_left) (genTail_mono W h inf_le_right))) _

  change gap _ Y ≤ _
  rw [gap,inf_comm,htail]
  rw [gap] at hgap
  linarith

end

omit [GenericKit] in
private lemma balance {δ B M z card mass k : ℝ}
    (hB : 0 < B) (hd : 0 < δ) (hk : 0 < k)
    (hδ : δ * (k+1) ≤ M/2) (hc : card * mass ≤ k * B)
    (hz : z ≤ (1+δ)*B) (hl : 0 ≤ z - (1-M/2)*B + card*(δ*mass)) :
    |z - B| ≤ M*B ∧ z - (1-M/2)*B + card*(δ*mass) ≤ M*B := by
  have := mul_le_mul_of_nonneg_left hc hd.le
  have := mul_le_mul_of_nonneg_right hδ hB.le
  rw [abs_le]
  have h1 : 0 ≤ δ * k * B := by positivity
  constructor
  · constructor <;> linarith [mul_nonneg hd.le hB.le]
  · linarith

theorem Polishable.gem [U.CI] (hp : r.Polishable A q c U)
    {o : r.Dots U q A} (hs : r.Settable A q c o)
    (hr : ∀ {k f}, A.slots = {k} → r.Fast U A k f →
      Tendsto (fun i => r.cashbox q A c i / c.unit i / r.sideMass i f *
        ∏ j, ((r.x f).speed (r.micro i f) * r.walk f j)) U.f (𝓝 (r.s0.sigma A))) :
    Nonempty (r.Gem U q A o c) := by
  obtain ⟨Z,hZ⟩ := hp.choose
  have step (m n : ℕ) :
      ∀ᶠ i in U.f, ∀ x : r.poses A i, x.Tier n →
        |rk (Z i x) - r.cashbox q A c i| ≤ (m+1:ℝ)⁻¹ * r.cashbox q A c i ∧
        ∀ W, ∀ h ∈ Set.Icc (0:ℝ) W, gap (genTail W h (Z i x))
          ((o.dots m i).sup fun g => genTail W h (c.cut i {x with offset := g})) ≤
            (m+1:ℝ)⁻¹ * h * r.cashbox q A c i := by
    obtain ⟨k,hk⟩ := o.count m
    let K := |k| + 1
    have hK : 0 < K := by unfold K; positivity
    let M := (m+1:ℝ)⁻¹
    let δ := M/2 / (K+1)
    have hd : 0 < δ := by unfold δ M; positivity
    filter_upwards [o.mem m,hk,hZ n δ hd,hs m n] with i hm hc uu lo x hx
    let X := fun g => c.cut i {x with offset := g}
    have cmp {h W : ℝ} (hh : 0 ≤ h) (hw : h ≤ W) :=
      compare (s := o.dots m i) (x := X) hh hw (lo x hx) (fun g hg =>
        (uu x hx).for_offset g (fun b hb => (S.chartAt (r.x b).style).cube_mono
          (Chip.side_le_rim ..) (hm g hg b hb)))
    have lower := (gap_nonneg ..).trans (cmp zero_le_one le_rfl)
    rw [one_mul] at lower
    have ct : (o.dots m i).card * c.mass i ≤ K * r.cashbox q A c i := by
      rw [cashbox,mul_comm (c.mass i) (r.facets ..),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right
        ((le_abs_self k).trans (le_add_of_nonneg_right zero_le_one))
        (facets_pos ..).le)) (c.mass_pos i).le
    obtain ⟨cost,le⟩ := balance (cashbox_pos ..) hd hK
      (div_mul_cancel₀ _ (by positivity : K+1 ≠ 0)).le ct (uu x hx).cost lower
    refine ⟨cost,fun W h hh => ?_⟩
    rw [mul_comm _ h, mul_assoc]
    exact (cmp hh.1 hh.2).trans (mul_le_mul_of_nonneg_left le hh.1)
  refine ⟨Z,@hr,?_,?_,?_⟩
  · intro n ε he
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
    filter_upwards [step m n] with i hi x hx
    exact (hi x hx).1.trans (mul_le_mul_of_nonneg_right
      ((one_div _).ge.trans hm.le) (cashbox_pos ..).le)
  · intro n ε he
    filter_upwards [hZ n ε he] with i hi x hx
    exact (hi x hx).for_offset
  · intro m n
    filter_upwards [step m n] with i hi x hx
    exact (hi x hx).2

end OAI.NumberTheory.Langlands.LatticeModifications.Station
