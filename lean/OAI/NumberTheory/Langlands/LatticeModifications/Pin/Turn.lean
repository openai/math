module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Prism
public import OAI.NumberTheory.Langlands.Fr.RibbonCost

/-!
# Pointwise cost of the melted cell joined to a turned test pivot

The shear coefficient has a valued depth. At saturation it is
a unit times the corresponding bracket (modulo the lower-cell deck
through depth), giving exactness even when the knob temperatures
are not at valued depths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Digit Real Fr Matrix Period

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Acl" => AinfC p
local notation "Mod" => Submodule Acl (ι → FrameC p)
variable {D : ℝ}

def sheet (c : Cell p ι) (w : ι → ℝ) : Mod :=
  deck c.lower ⊔ c.paint w

variable {g b : GL ι ℚ_[p.val]}

local notation "G" => fiber p (DA p (Rel g b))

variable [Fr.API p] [(fiber p (DA p (Rel g b))).Laws]

lemma cost_sheet (hlat : lat b ≤ lat g) (hD : 0 ≤ D)
    {c : Cell p ι} (hc : c.Fit)
    (hl : SubAt D (rat b) c.lower) (hu : SubAt D c.frame (rat g))
    {w : ι → ℝ} (hw : ∀ i ∈ c.pick, w i ∈ Set.Icc 0 D) :
    (G).cost (slice g b D (sheet c w)) = D * fare g c.frame + ∑ i ∈ c.pick, w i := by
  have H := Cell.price g b hlat hc hl hu hw (fun _ _ => lag_le_self) le_rfl
  rw [cost_slice_deck hlat hD hl ((subAt_of_deck_le hc.lower_le _).trans hu), sub_self, zero_add] at H
  rw [sheet,sup_comm,sub_eq_iff_eq_add.mp H,add_comm]

private lemma price_compare (hD : 0 ≤ D) {M N : Mod}
    (h : ∀ Z : Mod, deep p ι D ≤ Z → N ≤ Z → M ≤ Z) :
    (G).cost (slice g b D N) ≤ (G).cost (slice g b D M) := by
  have hs : slice g b D M ≤ slice g b D N :=
    shape_mono g b (sup_le (h _ le_sup_right le_sup_left) le_sup_right)
  have vm := slice_valid g b hD M
  have vn := slice_valid g b hD N
  exact sub_nonneg.mp (((G).gap_eq_cost_sub vm vn ((G).gap_of_le vm vn hs)) ▸
    (G).gap_nonneg vn vm)

lemma Turn_bill (hlat : lat b ≤ lat g) (hD : 0 ≤ D)
    {s : Stage p ι}
    (hl : SubAt D (rat b) s.cell.lower) (hu : SubAt D s.cell.frame (rat g))
    {f : Fr p ι} {d C : ℝ} {exact : Prop} (hC : D ≤ C)
    (ht : s.Turn f C d exact)
    {a l : ℝ} (ha : 0 ≤ a) (hℓ : l ∈ Set.Icc 0 D) :
    let bill := D * fare g s.cell.frame + min (a+d) l
    let cost := (G).cost (slice g b D (sheet s.cell (s.two a l) ⊔ deck f))
    bill ≤ cost ∧ (exact → bill = cost) := by
  dsimp only
  obtain ⟨c,hc,hp,hframe,hlow,hpath,q,r,hd,hb,hunit⟩ := ht
  rw [mul_comm] at hd
  subst d
  let n := min (a + (q:ℝ)*logP p) l
  have hn : n ∈ Set.Icc 0 D :=
    ⟨le_min (add_nonneg ha
      (mul_nonneg (by exact_mod_cast hb.q_nonneg) (logP_pos p).le)) hℓ.1,
      (min_le_right ..).trans hℓ.2⟩
  let w (i : ι) := if i = s.axis then n else 0
  have hw : ∀ i ∈ c.pick, w i ∈ Set.Icc 0 D := by
    intro i _
    unfold w
    split
    · exact hn
    · exact ⟨le_rfl,hD⟩
  have hl' := hl.trans (subAt_of_deck_le hlow.ge D)
  have hu' := (subAt_of_deck_le hframe.le D).trans hu
  have e := cost_sheet hlat hD hc hl' hu' hw
  rw [fare_of_deck_eq g hframe,hp] at e
  rw [show ∑ i ∈ s.cell.pick, w i = n by simp [w,hb.axis]] at e
  rw [← e]
  suffices h : ∀ Z : Mod, deep p ι D ≤ Z →
      let X := sheet s.cell (s.two a l) ⊔ deck f ≤ Z
      let Y := sheet c w ≤ Z
      (Y → X) ∧ (exact → X → Y) by
    have he := price_compare (g := g) (b := b) hD (fun Z hz => (h Z hz).1)
    exact ⟨he, fun h' => le_antisymm he <| price_compare hD (fun Z hz => (h Z hz).2 h')⟩
  intro Z hz
  have hz' := (deep_anti hC).trans hz
  have span_le (f : Fr p ι) :
      span C f ≤ Z ↔ deck f ≤ Z :=
    ⟨fun h => deck_le_span.trans h, fun h => sup_le h hz'⟩
  have hf : deck f ≤ Z ↔
      deck s.cell.lower ≤ Z ∧ c.frame.val.col s.pivot ∈ Z := by
    rw [← span_le,hpath,sup_le_iff,span_le, Submodule.span_singleton_le_iff_mem]
  simp only [sheet,sup_le_iff,hlow,Cell.paint_le_hears,hp,hf]
  constructor
  · rintro ⟨h0,h1⟩
    obtain ⟨h2,h3⟩ := hb.bound ((span_le _).mpr h0) ha h1
    exact ⟨⟨h0,h2⟩,h0,h3⟩
  · rintro he ⟨⟨h0,h1⟩,_,h2⟩
    exact ⟨h0,hb.exactBill ((span_le _).mpr h0) ha (hunit he) h1 h2⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Pin

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin.Cast

open Digit Real Fr Traj

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {J : Pin} {m : Micro} {u : ℝ} (A : Cast p ι J m u)

local notation "G" => fiber p (DA p A.E.Rel)

variable [Fr.API p] [(fiber p (DA p A.E.Rel)).Laws]

lemma point_cost {x : Knob} (hx : J.Fits x)
    {v : ℝ} (hv : v ∈ slit p)
    {f : Fr p ι} (hf : SubAt (x.h * exp (-v)) f (A.lo v))
    {d : ℝ} {exact : Prop} (ht : J.On p v →
      (A.atBand v).Turn f (J.cap * exp (-v)) ((p : ℝ)^(J.shift p v) * d) exact) :
    let D := x.h * exp (-v)
    let bill := D * fare A.E.g (A.prism v).first +
      J.pitch p v * (min (x.a+d) x.b) * exp (-v)
    let cost := (G).cost ((A.probe x).pay v ⊔ raw A.E.g A.E.b f D)
    bill ≤ cost ∧ (exact → bill = cost) := by
  intro D
  have hD : 0 ≤ D := mul_nonneg (hx.nonneg A.op) (exp_pos _).le
  let w := fun (e : ℤ × Stage p ι) i => temp x v e i * exp (-v)
  dsimp only
  have e : (A.probe x).pay v = slice A.E.g A.E.b D ((A.prism v).melt cell w) := rfl
  have based := A.based _ hx.le
  have hl : SubAt D (rat A.E.b) (A.prism v).last := based.lower _ hv
  have hu : SubAt D (A.prism v).first (rat A.E.g) := based.upper _ hv
  rw [e]
  by_cases h : J.On p v
  · have hu' : (A.prism v).melt cell w ≤ span D (rat A.E.g) :=
      (based.fit v hv).melt_le_first w |>.trans (deck_le_span.trans hu.span)
    rw [show raw A.E.g A.E.b f D = slice A.E.g A.E.b D (deck f) from rfl,
      ← slice_sup _ _ hu']
    let stage := A.atBand v
    let lab := (J.shift p v, stage)
    let P := exp (J.phase p v)
    have hb : P ≤ J.hi := h.2
    have hp : 0 ≤ P := (exp_pos _).le
    have scale : (p : ℝ) ^ J.shift p v = P * exp (-v) := by
      dsimp [P,phase]
      rw [exp_move, mul_comm (exp v), mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    have hpz := mul_nonneg hp (exp_pos (-v)).le
    have ew : w lab = stage.two ((P*exp (-v))*x.a) ((P*exp (-v))*x.b) := by
      funext i
      dsimp [w,lab,P,temp,Stage.two,phase]
      split_ifs <;> ring
    have ep : A.prism v = ⟨stage.cell.frame,stage.cell.lower,[lab]⟩ := ite_eq_left h
    have melt : (A.prism v).melt cell w = sheet stage.cell (w lab) := by
      rw [ep]
      simp [sheet,Ribbon.melt,cell,lab]
    rw [melt, ew]
    rw [ep] at hl hu ⊢
    rw [pitch_on h, mul_right_comm P, mul_min_of_nonneg _ _ hpz, mul_add]
    rw [scale] at ht
    apply Turn_bill based.le hD hl hu
      (mul_le_mul_of_nonneg_right hx.le (exp_pos _).le) (ht h) (mul_nonneg hpz hx.a_nonneg)
    exact ⟨mul_nonneg hpz hx.b_nonneg, by
      rw [mul_right_comm P]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hb hx.b_nonneg).trans hx.b_le)
        (exp_pos _).le⟩
  · have ep : A.prism v = ⟨A.lo v,A.lo v,[]⟩ := ite_eq_right h
    have melt : (A.prism v).melt cell w = deck (A.lo v) := by
      simp [ep,Ribbon.melt]
    have hp : raw A.E.g A.E.b f D ≤ slice A.E.g A.E.b D (deck (A.lo v)) :=
      shape_mono _ _ hf.span
    rw [melt,sup_eq_left.mpr hp]
    rw [ep] at hl hu ⊢
    dsimp only at hl hu ⊢
    rw [cost_slice_deck based.le hD hl hu,pitch_off h]
    simp

end OAI.NumberTheory.Langlands.LatticeModifications.Pin.Cast
