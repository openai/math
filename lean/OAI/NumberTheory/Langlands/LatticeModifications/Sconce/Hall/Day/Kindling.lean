module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Radius
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Upper.Energy

/-!
# Planting the well seed

A record divides among the basins of a radial tray at a fixed
speed. Its total fee's energy equals the charge in the radius
criterion; on reached sites the fee has reached its cap.
Thus if individually financed it is actually paid.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}
namespace Day

open FieldSetup
variable {d : h.Day} {n : d.Bir} {X Y : d.D.Rig} {Q : Reserve}
  {m : Radial h} {C : ℝ} {w : h.shape.Depths} {ap : Aperture h.shape} {t : ℝ}

def Plant (n : d.Bir) (m : Radial h) (w : h.shape.Depths) (C t : ℝ) (g : X.Notes) : Prop :=
  ∃ e : Fin m.n → X.Notes, (∀ i, n.tells X (e i) (m.basin w C i)) ∧ g = ∑ i, t • e i

structure Fed (d : h.Day) {X : d.D.Rig} (hx : d.k.on X) (Q : Reserve)
    (n : d.Bir) (m : Radial h) (w : h.shape.Depths) (C t : ℝ)
    (g : X.Notes) : Prop where
  plant : Plant n m w C t g
  weak : d.L hx Q - X.farm.cl g ∈ X.farm.special.gd.weak

namespace Plant

variable {g : X.Notes} (z : Plant n m w C t g)
include z

lemma pull (hp : d.Piano n ap) (r : X.Arrow Y) :
    Plant n m w C t (r.transplant.fee g) := by
  obtain ⟨e,h,rfl⟩ := z
  refine ⟨_,fun i => hp.pull (h i) r,?_⟩
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

lemma nonneg (hp : d.Piano n ap) (ht : 0 ≤ t) (y : X.Fingers) : 0 ≤ y.eval g := by
  obtain ⟨e,h,rfl⟩ := z
  rw [map_sum]; exact Finset.sum_nonneg fun i _ => by
    rw [map_smul]; exact mul_nonneg ht (hp.nonneg (h i) y)

private lemma lot (hm : m.Clean) :
    ∃ l : Birch.Lot X (Fin m.n), l.basin = m.basin w C ∧ (∀ i, l.slope i = t) ∧
      l.Fresh n ∧ g = l.bill := by
  obtain ⟨e,h,rfl⟩ := z
  exact ⟨⟨_,e,fun _ => t⟩,rfl,fun _ => rfl, ⟨h,fun _ _ ne => .inl (hm.sep ne)⟩,rfl⟩

lemma energy [HaveLocale] (hp : d.Piano n ap) (hm : m.Clean) (ord : h.g.Ordinary)
    (hx : d.k.on X) (Q) :
    (d.ward hx Q).C.delta d.θ (d.L hx Q) 0 g = m.energy w C t := by
  obtain ⟨l,b,s,good,rfl⟩ := z.lot hm
  change (d.k.epoch.ledger.crop X).delta _ (d.k.price X hx (h.pig Q)) _ _ = _
  rw [d.pure hx ord]
  refine ((hp.price good).pay _).trans ?_
  rw [b]
  simp only [s]
  exact hm.energy w C t

lemma at_reach (hp : d.Piano n ap) (pass : d.Passage n) (ht : 0 ≤ t)
    (hx : d.k.on X) (Q) (s : h.sky) (hs : s ∈ m.reach w C) :
    C * t ≤ (d.ward hx Q).fee g s := by
  by_contra! lt
  have u : {f : X.Notes → ℝ | f g < C * t} ∈ 𝓝 (d.bill hx Q s) :=
    (continuous_apply g).continuousAt (gt_mem_nhds lt)
  obtain ⟨_,⟨p,y,near,(hy : d.quote' y g < _),read,-⟩,hit⟩ :=
    ((pass.steps (X.prompt le_rfl) hx Q s u).and hs.2).exists
  obtain ⟨j,hj⟩ := hit p near
  obtain ⟨e,h',rfl⟩ := z
  refine hy.not_ge ?_
  rw [quote',map_sum,Finset.mul_sum]
  have nn := d.D.A.positive.le
  refine le_trans ?_ (Finset.single_le_sum
    (fun i _ => by rw [map_smul]; exact mul_nonneg nn (mul_nonneg ht (hp.nonneg (h' i) y)))
    (Finset.mem_univ j))
  rw [map_smul, smul_eq_mul, mul_comm t, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (?_ : C ≤ d.quote' y (e j)) ht
  rw [read _ _ (h' j)]
  exact (hp.valid (h' j)).le_height le_rfl hj

omit z in
lemma feasible (m : Radial h) (ap : Aperture h.shape) (hw : w.Native)
    {η : ℝ} (p : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (i : Fin m.n) j k,
      t ≤ η / m.n * ap.rate (m.y i) * w j k := by
  simp only [eventually_all]
  intro i j k
  have l : (0:ℝ) < m.n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
    (mul_pos (mul_pos (div_pos p l) (ap.pos _)) ((hw j).pos k)))

lemma fed (hp : d.Piano n ap) (hm : m.Clean) (ht : 0 ≤ t)
    {η : ℝ} (p : 0 < η)
    (cheap : ∀ i j k, t ≤ η / m.n * ap.rate (m.y i) * w j k)
    {hx : d.k.on X} (rest : d.L hx Q - η • d.H X ∈ X.farm.special.gd.weak) :
    d.Fed hx Q n m w C t g := by
  refine ⟨z,?_⟩
  obtain ⟨a,b,s,good,rfl⟩ := z.lot hm
  by_cases e : m.n = 0
  · have : IsEmpty (Fin m.n) := by rw [e]; infer_instance
    rw [Birch.Lot.bill, Fintype.sum_empty,map_zero,sub_zero]
    exact d.weak hx Q
  have pos : (0:ℝ) < m.n := by exact_mod_cast Nat.pos_of_ne_zero e
  refine hp.zone_many good (fun i => by rw [s]; exact ht) id m.y
    (fun _ => by rw [b]; rfl)
    (fun _ => η / m.n) (fun _ => div_pos p pos) ?_ ?_
  · intro i j k
    rw [s,b]; exact cheap i j k
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ pos.ne',
      map_smul]
    exact rest

end Plant

def Paced (d : h.Day) (n : d.Bir) : Prop :=
  ∀ {X : d.D.Rig} {m : Radial h} {v w} {C} {t : ℝ} {e g : X.Notes},
    w ≤ v → 0 ≤ t → Plant n m v C t e → Plant n m w C t g →
    ∀ z : X.Fingers, z.eval e ≤ z.eval g

lemma paced (slow : ∀ {X : d.D.Rig} {e f b c},
    n.tells X e b → n.tells X f c → b.y = c.y → b.U = c.U →
    b.cap ≤ c.cap → c.w ≤ b.w → ∀ z : X.Fingers, z.eval e ≤ z.eval f) :
    d.Paced n := by
  rintro X m v w C t _ _ le ht ⟨e,h,rfl⟩ ⟨f,g,rfl⟩ z
  rw [map_sum,map_sum]; refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul,map_smul]
  exact mul_le_mul_of_nonneg_left (slow (h i) (g i) rfl rfl le_rfl le z) ht

variable [Serre.Available.{0}] [HaveLocale]
    (hp : d.Piano n ap) (tenor : d.Tenor) (pass : d.Passage n)
    (hm : m.Clean) (ord : h.g.Ordinary)
include hp tenor pass hm ord

namespace Fed

variable {g : X.Notes} {hx : d.k.on X}
    (z : d.Fed hx Q n m w C t g)
include z

omit pass in
private lemma pay
    (earn : h.σ * m.energy w C t ≤ rk ((d.ward hx Q).tab (h.tone Q) h.home g)) :
    (d.ward hx Q).PaidUpThrough (h.tone Q) h.home g := by
  refine (tenor.upper hx Q).paid Snapshot.rk_bot (d.weak hx Q) z.weak ?_
  exact le_trans (mul_le_mul_of_nonneg_left
    (z.plant.energy hp hm ord hx Q).le h.sigma_pos.le) earn

lemma paid (ht : 0 ≤ t) (gain : m.Gain Q w t C) :
    (d.ward hx Q).PaidUpThrough (h.tone Q) h.home g := by
  refine pay hp tenor hm ord z (gain _ ?_)
  exact (((tenor.upper hx Q).tab_forms g).covers.subdomain (fun _ s => s.1)).down
    (z.plant.at_reach hp pass ht hx Q)

lemma paid_of_slower (ht : 0 ≤ t)
    (r : X.Arrow Y) {hy : d.k.on Y}
    (up : d.Fed hy Q n m w C t (r.transplant.fee g))
    (pace : d.Paced n) {v} (slow : v ≤ w) {g'}
    (new : d.Fed hy Q n m v C t g') (gain : m.Gain Q v t C) :
    (d.ward hx Q).PaidUpThrough (h.tone Q) h.home g := by
  refine pay hp tenor hm ord z ?_
  have pay' := paid hp tenor pass hm ord new ht gain
  have eq := pay' _ up.weak (fun _ => ⟨up.plant.nonneg hp ht _,
    pace slow ht up.plant new.plant _⟩)
  have fee : (d.ward hy Q).fee (r.transplant.fee g) = (d.ward hx Q).fee g :=
    funext fun s => pass.down r hx hy Q s g
  refine le_of_eq ?_
  calc
    _ = _ := congrArg (h.σ * ·) (up.plant.energy hp hm ord hy Q).symm
    _ = _ := eq.symm
    _ = _ := by rw [Ward.tab, Ward.tab, fee]

end Fed
end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
