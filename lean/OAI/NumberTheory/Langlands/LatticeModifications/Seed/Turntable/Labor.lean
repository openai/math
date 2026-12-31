module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Payroll

/-!
# Seed worker accounting

Contributions from one radial worker and a bank for negative pricing.
Split versions in case part of the slope is borne by an outside factor.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable

open CategoryTheory.Langlands
open FieldSetup Real Pin Lathe Rates
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}
    {x : Chip} {L : Lathe S.clock x m} {T : Type} [Fintype T]
    {B : Turntable L u T} {I : Type} [Fintype I]
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} [SemTensor C]

/-- Worker terms at one tile. -/
structure Lease (L : Lathe S.clock x m) (u : ℝ) (D : Vox R p C) (wide : Chip) (n : Fin m.trunc)
    (q : l.Quake) (s : Bool) (t : S.clock.Color) extends Show q s t m u where
  own : ∀ i, toShow.Owned i
  radial : D.Radial S wide m toShow.B g width
  cap : ∀ k ∈ L.field, ∀ i, k i ≤ capacity S.clock toShow.B g width wide n

/-- Lot hypotheses in the worker charges. `w` is the wide chip.
Sample labels for the lot include any passive offset already.
Tile separation is tested in its own patch. -/
structure Labor {τ : Type}
    (B : Turntable L u T) (D : Vox R p C)
    (w : Chip) (b : TrimBits) (t : S.clock.Color)
    (P : τ → SeedPatch q s)
    (y : B.Group × I → q.Pair) (d : B.Group × I → S.clock.Osc → ℝ) where
  n : Fin m.trunc
  bank : Finset m.Leaf
  radial : some (n,false) ∈ b.hands m
  keep : bank ⊆ b.hands m
  disjoint : some (n,false) ∉ bank
  lease : T → Lease L u D w n q s t
  cold : D.Cold w m bank P t u L.v (u * L.top)
  slot : T → τ
  z : B.Group × I → Offset S.n F
  ok (i) :
    let R := P (slot i.1.1)
    z i ∈ R.mask ∧ (y i).label = R.root.addr (z i) ∧
      y i ∈ R.root.shell (u • L.v)
  sep (i j) : slot i.1.1 = slot j.1.1 → (z i)⁻¹ * z j ∈ S.chart.cube m.coldSide →
    i.1.1 = j.1.1
  clear (i) (k) : D.ClearSong w (song s t (m := m) k (y i))
  press (i) : ∃ keys, L.o.Press u (B.focus i.1) keys (d i)
  test (i) : (lease i.1.1).Test (y i) (d i) True
  card : Fintype.card (B.Group × I) ≤ exp (m.lg ^ 20)

namespace Labor
variable {τ : Type} {P : τ → SeedPatch q s} {w : Chip} {b : TrimBits}
  {y : B.Group × I → q.Pair} {d : B.Group × I → S.clock.Osc → ℝ}
  (A : B.Labor D w b t P y d) (i : B.Group × I)

def rent (_A : B.Labor D w b t P y d) (i : B.Group × I) (g : S.clock.Osc → ℝ)
    (j : B.Group × I) : ℝ :=
  if i.1.1 = j.1.1 then g ⬝ᵥ d j - 2 * m.coldFee u else 0

def high (_A : B.Labor D w b t P y d) (i : B.Group × I) (g : S.clock.Osc → ℝ) :=
  g ⬝ᵥ d i + 2 * m.coldFee u

def ice (_A : B.Labor D w b t P y d) (i j : B.Group × I) :=
  if i.1.1 = j.1.1 then 0 else u * L.top

lemma fee_pos (_A : B.Labor D w b t P y d) : 0 < m.coldFee u :=
  mul_pos B.hu (by positivity)

lemma tol_pos (_A : B.Labor D w b t P y d) : 0 < m.coldTol u := mul_pos B.hu (exp_pos _)

include A

lemma focus_le : u • B.focus i.1 ≤ d i :=
  fun k => (Organ.finger_near B.hu ((A.press i).choose_spec k)).1

lemma depth_nonneg : 0 ≤ d i :=
  (smul_nonneg B.hu.le (L.focus_nonneg (B.mem i.1))).trans (A.focus_le i)

lemma high_nn {g} (hg : 0 ≤ g) : 0 ≤ A.high i g :=
  add_nonneg (dotProduct_nonneg_of_nonneg hg (A.depth_nonneg i))
    (mul_nonneg (by norm_num) A.fee_pos.le)

section
variable [LocalCore C]

lemma radial_charge {g} (hg : g ∈ Set.Icc 0 (B.k i.1)) :
    Charge (u*L.top)
      (fun j => genRed (u*L.top)
        (D.leaf w (song s t (some (A.n,false)) (y j)) 0))
      (m.leafTail 0) i (A.rent i g) (A.high i g) (m.coldTol u) := by
  have small : fuzz m u ≤ 2*m.coldFee u := by
    growth unfold [fuzz,Micro.coldFee] [B.hu,L.hm]
  let h := A.lease i.1.1
  have pay := h.radial.pays h.ht B.hu h.hz h.has (mul_pos B.hu L.bound.pos)
    (by growth [B.hu,L.bound,L.hm]) A.n
    (fun k => ⟨hg.1 k,(hg.2 k).trans (h.cap _ (B.mem i.1) _)⟩)
    (fun k _ => h.own k)
    y (lo := A.rent i g) (hi := fun j => if j = i then A.high i g else u*L.top)
    (fun j => A.clear j _) (by
      intro j
      rw [rent]
      split
      · rename_i e
        have t := A.test j
        rw [← e] at t
        refine .inr ⟨t.close, _, t.mem, t.pitch, t.shell, sub_le_sub_left small _, ?_⟩
        split
        · rename_i e; subst j
          exact .inr ⟨t.target trivial,add_le_add_right small _⟩
        · exact .inl le_rfl
      · rename_i ne
        exact .inl ⟨le_rfl, by split; rename_i e; subst j; contradiction; exact le_rfl⟩)
  rw [mul_assoc] at pay
  exact charge (h := fun j => if j = i then A.high i g else u*L.top)
    (m.leafTail_pos _).le A.tol_pos.le (A.high_nn i hg.1) (by simp)
    (pay.mono (m.leafTail_pos _).le le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_left
        (by growth unfold [Micro.coldTol] [B.hu,L.hm]) (m.leafTail_pos _).le))


lemma cold_charge :
    Charge (u*L.top)
      (fun j => genRed (u*L.top) (D.bank w A.bank ((y j).site s |>.songs t m)))
      (m.leafTail 0 ^ A.bank.card) i (A.ice i) (m.coldFee u) (m.coldTol u) := by
  have pay := A.cold A.card y (fun j => A.slot j.1.1) A.z A.ok i
  have ch := charge (i := i) (pow_nonneg (m.leafTail_pos _).le _) A.tol_pos.le
    A.fee_pos.le (by simp) pay
  refine ch.mono (fun j => ?_) le_rfl le_rfl
  rw [ice]
  split
  · exact le_sup_right
  · rename_i ne
    apply le_sup_of_le_left
    exact le_of_eq (ite_eq_right (fun hc => ne (A.sep i j hc.1 hc.2))).symm

end

lemma fee_cover (g : S.clock.Osc → ℝ) (j) :
    B.coupon.fee i.1 j.1 ≤
      max (A.rent i g j + (A.rent i (B.k i.1 - g) j + A.ice i j)) 0 := by
  by_cases e : i.1.1 = j.1.1
  · rw [B.fee e,rent,rent,ice,ite_eq_left e,ite_eq_left e,ite_eq_left e,sub_dotProduct]
    apply max_le_max_right
    have t : u * B.rent i.1 j.1 ≤ B.k i.1 ⬝ᵥ d j := by
      unfold Turntable.rent
      rw [← smul_eq_mul,← dotProduct_smul]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (A.focus_le j a) ((B.mem _).1 a)
    have h : 4 * m.coldFee u ≤ u * pad m := by
      growth unfold [Micro.coldFee,pad] [L.hm,B.hu]
    linarith
  · rw [B.foreign e,rent,rent,ice,ite_eq_right e,ite_eq_right e,ite_eq_right e,zero_add,zero_add]
    exact le_max_left ..

lemma fee_visible (g : S.clock.Osc → ℝ) :
    A.high i g + (A.high i (B.k i.1 - g) + m.coldFee u) ≤
      B.coupon.fee i.1 i.1 + slip m u := by
  rw [B.fee rfl]
  grw [← le_max_left]
  rw [high,high,sub_dotProduct]
  have hd := L.score_le (B.mem i.1) ⟨(B.mem _).1,le_rfl⟩
    (div_nonneg B.hu.le m.M_pos.le)
    (s := d i) (r := u • B.focus i.1)
    (fun a => (Organ.finger_near B.hu ((A.press i).choose_spec a)).2)
  rw [dotProduct_smul,smul_eq_mul] at hd
  have h : m.lg^(0.02:ℝ) * (u/m.M) + 5 * m.coldFee u ≤ 3*u*pad m := by
    growth unfold [Micro.coldFee,pad] [L.hm,B.hu]
  unfold slip Turntable.rent
  linarith only [hd,h]

end Labor
namespace Labor
variable [LocalCore C] [TailTensor C] [Subsingleton (Eval C)] [VelocityKit.{0}]
  {τ : Type} {P : τ → SeedPatch q s} {w : Chip} {b : TrimBits}
  {y : B.Group × I → q.Pair} {d : B.Group × I → S.clock.Osc → ℝ}
  {v : Vocalist R p C}
  (A : B.Labor v.vox w b t P y d) (hr : v.vox.RankLaw)
include A hr

lemma wide (i) {g} (hg : g ∈ Set.Icc 0 (B.k i.1)) :
    Billed (u*L.top) (fun j => v.vox.hands w b (((y j).site s).songs t m))
      (b.wages m) i (A.rent i (B.k i.1 - g) + A.ice i)
      (A.high i (B.k i.1 - g) + m.coldFee u) (m.coldTol u + m.coldTol u) :=
  payroll w (fun j => ((y j).site s).songs t m)
    b hr _ A.radial _ A.keep A.disjoint (fun j k _ => (A.clear j k).1)
    (mul_pos B.hu L.bound.pos)
    (A.radial_charge i ⟨sub_nonneg.mpr hg.2, sub_le_self _ hg.1⟩)
    (A.cold_charge i)

lemma stakes :
    B.coupon.Stakes (u*L.top)
      (fun j => genRed (u*L.top) (v.vox.hands w b (((y j).site s).songs t m)))
      (b.wages m) (slip m u) (toll m u) := by
  refine Coupon.stakes (TrimBits.wages_pos ..).le (slip_pos m B.hu).le
    (toll_pos m B.hu).le (fun i => ?_)
  refine (A.wide hr i (g := 0) ⟨le_rfl,(B.mem _).1⟩).toCharge.mono ?_ ?_ ?_
  · intro j
    refine (A.fee_cover i 0 j).trans (max_le_max_right _ (add_le_of_nonpos_left ?_))
    rw [rent]; split
    · rw [zero_dotProduct]; linarith [A.fee_pos]
    · exact le_rfl
  · exact (le_add_of_nonneg_left (A.high_nn i (le_refl _))).trans (A.fee_visible i 0)
  · unfold toll; linarith [A.tol_pos]

lemma split (i) {g} (hg : g ∈ Set.Icc 0 (B.k i.1))
    {X : C} {extra : B.Group × I → Sb X} {earned : ℝ}
    (hx : Charge (u*L.top) extra earned i (A.rent i g) (A.high i g) (m.coldTol u)) :
    ∃ ℓ a e ℓ' a' e',
      Charge (u*L.top) extra earned i ℓ a e ∧
      Billed (u*L.top) (fun j => v.vox.hands w b (((y j).site s).songs t m))
        (b.wages m) i ℓ' a' e' ∧
      (∀ j, B.coupon.fee i.1 j.1 ≤ max (ℓ j + ℓ' j) 0) ∧
      a+a' ≤ B.coupon.fee i.1 i.1 + slip m u ∧ e+e' ≤ toll m u :=
  ⟨_,_,_,_,_,_,hx,A.wide hr i hg,A.fee_cover i g,A.fee_visible i g,
    by unfold toll; linarith [A.tol_pos]⟩

end Labor
end OAI.NumberTheory.Langlands.LatticeModifications.Seed.Turntable
