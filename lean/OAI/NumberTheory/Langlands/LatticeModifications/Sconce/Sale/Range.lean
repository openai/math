module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air

/-! # Reading seller wages by dock -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale

open FieldSetup Wall Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  {x : h.Blaze}

lemma wing_bounds (d : x.Dock) (k) : wing d k ∈ Set.Icc (0:ℝ) 1 := by
  simp only [wing]
  split <;> simp

lemma sum_wing (x : h.Blaze) :
    (∑ d : x.Dock, wing d) = 1 := by
  ext k
  simp [Finset.sum_apply, wing]

open Pie Garland Marks

variable (r : Sale x)

abbrev Gem := Baste.Gem r.I x.G.marks.Atom

def ticket (j : r.Gem) : x.G.marks.Invoice r.b :=
  ⟨r.π j.idx, j.unit⟩

def bill (d : x.Dock) (i : r.I) (j : r.Gem) :=
  (r.send d i).bill p r.chart 1 (r.ticket j)

set_option backward.isDefEq.respectTransparency.types false in
lemma bill_sum (i) (j : r.Gem) :
    ∑ d, r.bill d i j = r.a.bid r.score r.χ r.E i j := by
  have h1 (a) : ∑ d : x.Dock, r.chart.partialScore (wing d) a = r.chart.score a := by
    rw [← Chart.partialScore_one]
    simp only [Chart.partialScore, ← map_sum, sum_wing]
  simp only [bill, send, Order.bill, Command.fare, Order.use, ticket]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← map_sum, ← map_sum,
    ← Finset.sum_mul, sum_wing, one_mul, one_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, h1, h1]
  rfl


lemma bill_nn (hr : r.Pre) (d) (j : r.Gem) (hn : ∀ i, 0 ≤ j.unit i) :
    0 ≤ r.bill d j.idx j := by
  simp only [bill, send, Order.bill, Command.fare, Order.use, ticket,
    sub_self,mul_zero,add_zero]
  rw [tally_hope]
  refine mul_nonneg hr.sound.small.sigma.le (Finset.sum_nonneg fun k _ => ?_)
  rw [smul_eq_mul]
  refine mul_nonneg (mul_nonneg (wing_bounds d k).1 (hr.wage _).1.le)
    (Finset.sum_nonneg fun w _ => ?_)
  exact mul_nonneg (x.good.mass_pos ..).le (hn _)

variable (c : ℝ) (k : r.a.knot) (v : PieSeason)

abbrev read (d) (X : x.G.Plates l) :=
  Read r.chart r.D r.K₀ v (r.orders k d) (r.θ*c) X

/-- Redeemed through enough of each jewel's test: suffices through
depth θ * (K * E * c). -/
def LitTest (X : x.G.Plates l) (i : r.I)
    (price : x.G.marks.Atom → ℝ) (d : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) (r.θ * d), t ≤ r.θ * (r.K₀ * r.E * c) →
    ∀ b, x.G.marks.Receives r.D _ (X b) t (r.π i) (r.θ • price)

set_option backward.isDefEq.respectTransparency.types false in
def Gift (z : r.Z) (X : x.G.Plates l) : Prop :=
  r.w.Redeems (fun _ => r.χ) r.η z (r.LitTest c X)


variable {r c k v}

lemma Ready.readout (hr : r.Ready c) {z X} (gift : r.Gift c z X)
    (hit : r.a.Hit r.w c z) (k : r.a.knot)
    (hv : 1 ≤ v.B) :
    ∃ wage : x.Dock → ℝ,
      (∀ d, r.read c k v d X false (wage d)) ∧
      let due := 1 + ∑ j ∈ k.paid, (r.a.grid r.w c z).bid j
      due ≤ r.plus k + ∑ d, wage d ∧
      (k.colors = (r.a.grid r.w c z).close r.a.c.τ →
        (∀ d, r.read c k v d X true (wage d)) ∧
        (∀ d, 0 ≤ wage d) ∧ r.plus k + ∑ d, wage d = due) := by
  obtain ⟨a,jewel,lo,hi⟩ := hr.strong.portfolio hr.sound hr.trial gift hit k
  let wage d := ∑ j : k.paid, r.bill d (k.vote j) (a j)
  have total : ∑ d, wage d = ∑ j : k.paid, r.a.bid r.score r.χ r.E (k.vote j) (a j) := by
    simp only [wage]; rw [Finset.sum_comm]; simp only [bill_sum]
  have rd (d) (e) (he : e = true → ∀ j, (a j).idx = k.vote j) :
      r.read c k v d X e (wage d) := by
    refine ⟨1,⟨le_rfl,hv⟩,fun j => r.ticket (a j), ?_, ?_, ?_, rfl⟩
    · exact fun h => ⟨rfl,fun j => congrArg r.π (he h j)⟩
    · intro j
      rw [one_mul]
      exact (jewel j).cheap

    · intro j b
      obtain ⟨d',hd,deep⟩ := (jewel j).through
      have cost : (r.ticket (a j)).cost (r.θ*c) = r.θ • (c • (a j).unit) := by
        rw [smul_smul]; rfl
      rw [cost,one_mul,mul_assoc,mul_comm c]
      apply deep
      · exact ⟨mul_nonneg hr.rate.le
          (mul_nonneg (mul_nonneg hr.strong.kit.le (hr.tax_pos _).le) hr.trial.money.le),
          mul_le_mul_of_nonneg_left hd hr.rate.le⟩
      · exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr.tax_le _) hr.strong.kit.le)
            hr.trial.money.le) hr.rate.le
  refine ⟨wage,fun d => rd d _ (by simp), ?_, fun eq => ?_⟩
  · rw [total]
    exact lo
  · obtain ⟨on,due⟩ := hi eq
    rw [total]
    refine ⟨fun d => rd d _ (fun _ => on), fun d => Finset.sum_nonneg fun j _ => ?_, due⟩
    rw [← on j]
    exact bill_nn r hr.toPre d _ (jewel j).nice

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Sale
