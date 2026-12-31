module

public import OAI.NumberTheory.Langlands.LatticeModifications.SinglePin
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Both
import OAI.NumberTheory.Langlands.LatticeModifications.Surface.Steps

/-! # Finite-array criterion for pressure levels -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule
open Filter _root_.Topology Surface
open scoped Ac
universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {c : Capsule C sites}
  {hc : c.Valid U} {v : Viewport U}
  {S : ℕ → Set (Σ i, sites i)}

@[expose] public def Earns (c : Capsule C sites) (v : Viewport U)
    (S : ℕ → Set (Σ i, sites i)) (σ : I → ℝ) (h r : ℝ) : Prop :=
  ∃ (n : ℕ) (k : ℝ), ∀ᶠ i in U.f, ∃ l : Finset (sites i),
    (∀ x ∈ l, (⟨i,x⟩ : Σ i, sites i) ∈ S n) ∧
    l.card * c.mass i ≤ k * (c.unit i * σ i) ∧
    r * (c.unit i * σ i) * v.width i ≤ rk (l.sup fun x => c.item v i x h)

local notation "P" => c.dialTone hc v
local notation "D" => (⋃ n, U.sees (S n))

variable {σ : I → ℝ} {s h r : ℝ}

omit [Serre.Available.{u}] in
lemma bid (l : ∀ i, Finset (sites i)) (i) :
    r * (c.unit i * σ i) * v.width i ≤ rk (c.trays v l h i) ↔
      r * σ i ≤ rk (c.trays v l h i) / (c.sound v).scale i := by
  rw [le_div_iff₀ ((c.sound v).scale_pos i)]
  apply eq_iff_iff.mp
  congr 1
  change _ = r * σ i * (v.width i * c.unit i)
  ring

public lemma Earns.le
    (rich : (P).Rich D) (hs : Tendsto σ U.f (𝓝 s))
    (he : c.Earns v S σ h r) :
    r * s ≤ (P).level D h := by
  classical
  obtain ⟨n,k,e⟩ := he
  choose! l sub card value using
    (eventually_iff_exists_mem.mp e).choose_spec.2
  have hm := (eventually_iff_exists_mem.mp e).choose_spec.1
  have ok : c.ListOK U (S n) l := by
    refine ⟨⟨k*s+1,?_⟩, eventually_of_mem hm sub⟩
    filter_upwards [hm,(hs.const_mul k).eventually (ge_mem_nhds (lt_add_one _))] with i hi b
    refine (card i hi).trans ?_
    rw [mul_comm (c.unit i),← mul_assoc]
    exact mul_le_mul_of_nonneg_right b (c.unit_pos i).le
  obtain ⟨x,q⟩ := ok.has_quote hc v h
  have form := rich.plateau_forms
    (isOpen_iUnion (fun _ => (U.isClopen_sees _).isOpen)) h
  have le := q.le (hc := hc) (form.covers.subdomain (Set.subset_iUnion (fun i => U.sees (S i)) n))
  refine le_trans ?_ (rk_mono le)
  refine le_of_tendsto_of_tendsto (hs.const_mul r) q.shows.tendsto ?_
  filter_upwards [hm] with i hi
  exact (bid _ i).mp (value i hi)

omit [Serre.Available.{u}] [GenericKit.{0}] in
private lemma two_gaps {L : Type*} [Lattice L] [Ranked L]
    {x y z : L} {r : ℝ} (a : gap y z < (rk y - r)/2) (b : gap z x < (rk y - r)/2) : r < rk x := by
  unfold gap at a b
  linarith [rk_mono (inf_le_right (a := y) (b := z)),rk_mono (inf_le_right (a := z) (b := x))]

lemma take_quote [U.CI] (rich : (P).Rich D)
    (ms : Monotone S) {r : ℝ} (lt : r < (P).level D h) :
    ∃ n l x, c.Quote v (S n) h x l ∧ r < rk x := by
  let y := (P).plateau D h
  change r < rk y at lt
  let ε := (rk y - r) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr lt)
  have o n := (U.isClopen_sees (S n)).isOpen
  obtain ⟨n,a⟩ := (rich.plateau_iUnion o (fun _ _ i => U.sees_mono (ms i)) h he).exists
  let z := (P).plateau (U.sees (S n)) h
  change gap y z < ε at a
  have form := (rich.subset (Set.subset_iUnion _ n)).plateau_forms (o n) h
  obtain ⟨l,x,q,b⟩ := Sold.approx form he
  refine ⟨n,l,x,q,?_⟩
  exact two_gaps a b

public lemma earns [U.CI]
    (rich : (P).Rich D) (ms : Monotone S) (hs : Tendsto σ U.f (𝓝 s))
    (pos : 0 < s) (lt : r * s < (P).level D h) :
    c.Earns v S σ h r := by
  obtain ⟨n,l,x,q,gt⟩ := take_quote rich ms lt
  obtain ⟨b,d⟩ := q.card
  let k := (b+1) / s
  have e : b < k * s := by unfold k; rw [div_mul_cancel₀ _ pos.ne']; simp
  refine ⟨n,k,?_⟩
  filter_upwards [d, q.sub, (hs.const_mul k).eventually (le_mem_nhds e),
    (hs.const_mul r).eventually_lt q.shows.tendsto gt] with i hi sub j a
  refine ⟨l i,sub,hi.trans ?_,(bid l i).mpr a.le⟩
  rw [mul_comm (c.unit i),← mul_assoc]
  exact mul_le_mul_of_nonneg_right j (c.unit_pos i).le

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
