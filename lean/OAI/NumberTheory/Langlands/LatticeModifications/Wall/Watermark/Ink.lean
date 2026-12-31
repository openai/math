module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spout
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Frond
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Brush

/-!
# Printable basin fees

The certificate retains all assertions needed later including the
axle pump certificate at the shade, for the slice formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open Ordnance

structure Die (A : Ordnance S) where
  p : Surface A.D S
  valid : (p.basin A.depth).Valid
  mild : (p.basin A.depth).Mild (A.depth / 4)

abbrev Die.basin (z : Die A) : Basin A.D S := z.p.basin A.depth

lemma die_of_valid
    (hd : ∃ q : ℚ, A.depth = q * Real.log R.p)
    {b : Basin A.D S} (v : b.Valid) (m : b.Mild (A.depth / 4)) :
    ∃ z : Die A, z.basin = b := by
  have rat : ∃ q : ℚ, b.cap / A.depth = q := by
    obtain ⟨x,hx⟩ := hd
    obtain ⟨y,hy⟩ := v.cap_rat
    have nz : Real.log R.p ≠ 0 := right_ne_zero_of_mul (hx ▸ A.positive.ne')
    exact ⟨y/x,by rw [hx,hy,mul_div_mul_right _ _ nz,Rat.cast_div]⟩
  let f : Face S := ⟨b.w,v.native,v.rat,b.cap / A.depth,div_pos v.cap_pos A.positive,rat⟩
  have bound : f.cap • f.w ≤ .const (1/2) := by
    intro i j
    change b.cap / A.depth * b.w i j ≤ 1 / 2
    rw [div_mul_eq_mul_div,div_le_iff₀ A.positive]
    exact (m i j).trans ((div_eq_inv_mul ..).le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) A.positive.le))
  obtain ⟨g,e⟩ := Badge.coast_surjective b.y
  let p : Surface A.D S := ⟨g,b.U,f,v.large,bound⟩
  have t : p.basin A.depth = b := by
    change Basin.mk g.coast b.w (b.cap / A.depth * A.depth) b.U = b
    rw [div_mul_cancel₀ _ A.positive.ne',e]
  exact ⟨⟨p,t.symm ▸ v,t.symm ▸ m⟩,t⟩

structure Rate (S : Shape R) where
  val : S.Coast → ℝ
  pos (y) : 0 < val y
  ready {A : Ordnance S} : A.Armed →
    ∀ b, ∀ᶠ X : A.Rig in atTop, X.Spigot b (val b.coast)

lemma rate [PumpAPI S] : Nonempty (Rate S) := by
  choose r pos p using (PumpAPI.spigot (S := S))
  exact ⟨⟨r,pos, fun ha b => p b.coast ha rfl⟩⟩

def SetUp (w : Rate S) (X : A.Rig) (b : Badge S R.home) : Prop :=
  ∀ Y, X ≤ Y → b.Leafy Y.O.level ∧ Y.Spigot b (w.val b.coast)

lemma set_up [ScreenAPI R] (leaf : ∀ᶠ l in atTop, ∀ b : Badge S R.home, b.Leafy l)
    (ha : A.Armed) (w : Rate S) (b : Badge S R.home) :
    ∀ᶠ X : A.Rig in atTop, SetUp w X b := by
  have : Nonempty A.Rig := ha.policy.inhabited
  have : IsDirectedOrder A.Rig := ⟨ha.upper⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    ((ha.tendsto_level_watermark.eventually leaf).and (w.ready ha b))
  exact (eventually_ge_atTop X).mono fun _ lo Y hi =>
    ⟨(hX Y (lo.trans hi)).1 b,(hX Y (lo.trans hi)).2⟩

def Printed (w : Rate S) (X : A.Rig) (d : VDivR X.farm.param) (b : Basin A.D S) : Prop :=
  (∃ z : Die A, z.basin = b ∧ SetUp w X z.p.b ∧ X.Pumped z.p.axle d) ∧
  ∃ r > 0, X.Apertured d r

lemma printed
    [AxleLaw S] [BuildAPI R] [PlateauAPI R] [ScreenAPI R] [PlumbAxleLaw S]
    (k : Keys S) (tall : Tall S)
    (leaf : ∀ᶠ l in atTop, ∀ b : Badge S R.home, b.Leafy l)
    (hw : Wakes R) (w : Rate S) (ha : A.Armed)
    (hd : ∃ q : ℚ, A.depth = q * Real.log R.p)
    {b : Basin A.D S} (v : b.Valid) (m : b.Mild (A.depth / 4)) :
    ∀ᶠ X in atTop, ∃ d, Printed w X d b := by
  obtain ⟨z,rfl⟩ := die_of_valid hd v m
  filter_upwards [ha.pumped_plus tall z.p.good (z.p.viable k hw),set_up leaf ha w z.p.b]
  rintro X ⟨d,p,a⟩ u
  exact ⟨d,⟨z,rfl,u,p⟩,a⟩

namespace Printed
variable {w : Rate S} {X Y : A.Rig} {d : VDivR X.farm.param} {b : Basin A.D S}
  (h : Printed w X d b)
include h

lemma pull [PlateauAPI R] [S.CanopyAPI] (ha : A.Armed) (f : X.Arrow Y) :
    Printed w Y (f.transplant.fee d) b := by
  obtain ⟨⟨z,rfl,u,p⟩,r,hr,a⟩ := h
  exact ⟨⟨z,rfl,fun _ he => u _ (f.le.trans he),p.pull ha f (u _ le_rfl).1.settled⟩,
    r,hr,a.pull ha f⟩

lemma valid : b.Valid := by obtain ⟨z,rfl,_⟩ := h.1; exact z.valid

lemma mild : b.Mild (A.depth / 4) := by obtain ⟨z,rfl,_⟩ := h.1; exact z.mild

lemma eff : VDivR.Eff d := by obtain ⟨_,_,_,p⟩ := h.1; exact p.eff

lemma read (k : Keys S) {F} {C : Scene S F} {t} (act : A.Active C t)
    (x : C.Strings) (i) :
    X.M.read X.r t x i d = b.stoneHeight x i := by
  obtain ⟨z,rfl,_,p⟩ := h.1
  exact z.p.read k p act x i

lemma through {g : Badge S R.home} (e : g.coast = b.y) :
    X.Spigot g (w.val b.y) ∧ X.Drip g d := by
  obtain ⟨z,rfl,u,p⟩ := h.1
  exact ⟨(u _ le_rfl).2.sibling e.symm,p.toDrip.sibling e.symm⟩

end Printed
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
