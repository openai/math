module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Slot

/-!
# Ground bare mintage from annual parades

KS receipts from capsules give prize witnesses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Cube PIT Supply LongBridge Mandate Sleeve Rees Peak Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}
  [Serre.Available.{0}]

section

variable {ρ : Roster} {T : Wall.Shape ρ} {x y' : Pod T M} {v : Arena T M}

variable {r : Cab M P} {b : Booth (Worth.Mask S) (dial r) x y'} {Ω : Worth.Mask S}

/-- Zero-yaw value of a booth at given widths. -/
def ClearAt (b : Booth (Worth.Mask S) (dial r) x y') (Ω : Worth.Mask S) :=
  ∀ a : Bracket x y', a.left.yaw = 0 → a.right.yaw = 0 →
    b.chest a = chest r Ω (a.left.width + a.right.width) a.box

lemma prize_of_receipt
    {p : Duo x y' v} {L : High v} {R : Crown v}
    (ct : ClearAt b Ω) (val : (b.bourse Ω).Valid p L R)
    {n : ℕ} {B : Box M n} {w : Vtx n → Qty} {j : ℚ} (pos : 0 < j)
    (q : Vtx n → Seat x y')
    (qa : ∀ s, (q s).a = 0) (qb : ∀ s, (q s).b = 0)
    (cost : ∀ s, w s = (q s).cost)
    (rc : Receipt (b.bourse Ω) p L j
      (fun s => (q s).bracket (B.obj s)) B.edge) :
    Prize r Ω j B w := by
  let a s := (q s).bracket (B.obj s)
  refine ⟨fun s => b.chest (a s), ?_,
    fun s t g => Chest.deltaMap Ω j _ _ (B.edge s t g), ?_, ?_⟩
  · intro s
    rw [cost]
    exact ct _ (qa s) (qb s)
  · exact fun k => (rc.ks k).le
  · intro s t g m
    exact val.natural (a := ⟨a s, rc.valid s⟩) (d := ⟨a t, rc.valid t⟩)
      ⟨j,pos,le_rfl⟩ m ⟨B.edge s t g, rc.earns s t g⟩

def pivot (P : Site l y) (x y' : Pod T M) (z : Qty) : Seat x y' :=
  ⟨z.onSlots P.X.slots, z.onSlots P.Y.slots, 0, 0⟩

omit [Serre.Available] in
lemma pivot_cost (h : P.Good) {z : Qty} (hz : P.F.supports z) :
    z = (pivot P x y' z).cost := by
  funext c
  simp only [Seat.cost, pivot, Qty.onSlots, Pi.add_apply, h.left, h.right,
    Finset.mem_singleton]
  split
  · rename_i hc
    rw [ite_eq_right (hc ▸ h.sane.diff), add_zero]
  · split
    · rw [zero_add]
    · rename_i hx hy
      rw [hz, add_zero]
      intro hc
      rcases Finset.mem_union.mp hc with l|r
      · exact hx (h.slot_x l)
      · exact hy (h.slot_y r)

omit [Serre.Available] in
lemma pivot_hop (z w : Qty) :
    Seat.Hop (pivot P x y' w) (pivot P x y' z) (pivot P x y' (z+w)) := by
  constructor
  · funext c
    simp only [pivot, Qty.onSlots, Pi.add_apply]
    split <;> simp
  · funext c
    simp only [pivot, Qty.onSlots, Pi.add_apply]
    split <;> simp
  · simp [pivot]
  · simp [pivot]

omit [Serre.Available] in
lemma pivot_left (h : P.Good) {w : Qty} (hw : P.X.supports w) :
    pivot P x y' w = Seat.left w 0 := by
  simp only [pivot, Seat.left, Seat.mk.injEq]
  refine ⟨?_, ?_, trivial, trivial⟩ <;> funext c
  · simp only [Qty.onSlots, h.left, Finset.mem_singleton]
    split
    · rfl
    · exact (hw c (fun hc => by have := h.slot_x hc; contradiction)).symm
  · simp only [Qty.onSlots, Pi.zero_apply, h.right, Finset.mem_singleton]
    split
    · rename_i e; exact hw c (fun hc => h.sane.diff ((h.slot_x hc).symm.trans e))
    · rfl

omit [Serre.Available] in
lemma pivot_right (h : P.Good) {w : Qty} (hw : P.Y.supports w) :
    pivot P x y' w = Seat.right w 0 := by
  simp only [pivot, Seat.right, Seat.mk.injEq]
  refine ⟨?_, ?_, trivial, trivial⟩ <;> funext c
  · simp only [Qty.onSlots, Pi.zero_apply, h.left, Finset.mem_singleton]
    split
    · rename_i e; exact hw c (fun hc => h.sane.diff (e.symm.trans (h.slot_y hc)))
    · rfl
  · simp only [Qty.onSlots, h.right, Finset.mem_singleton]
    split
    · rfl
    · exact (hw c (fun hc => by have := h.slot_y hc; contradiction)).symm

theorem prize_of_coupon
    {p : Duo x y' v} {L : High v} {R : Crown v}
    (h : P.Good) (ct : ClearAt b Ω) (val : (b.bourse Ω).Valid p L R)
    {j : ℚ} (pos : 0 < j)
    {n : ℕ} {w : Qty} {z : Vtx n → Qty}
    {Y : Fin n → I → Tokens} {G : Battery M}
    {f : ∀ i, StepOp (Y i) G}
    {A : Vtx n → I → Tokens} {m : I → Marker} {E : Battery M} {c : ℝ}
    (pay : Coupon (b.bourse Ω) p L (pivot P x y' w) f)
    (pack : Packed v.wharf.st f A m z E c)
    (sup : ∀ s, P.F.supports (z s))
    (fits : ∀ s, (pivot P x y' (z s)).Fits p j)
    (hop : ∀ s t, Edge s t → z t = z s + w) :
    Prize r Ω j (strideBox f A E) z := by
  have cost s : z s = (pivot P x y' (z s)).cost := pivot_cost h (sup s)
  apply prize_of_receipt ct val pos _ (fun _ => rfl) (fun _ => rfl) cost
  apply pay pos _ fits
  · intro s t e
    rw [hop s t e]
    exact pivot_hop ..
  · rwa [← funext cost]

end

variable {ρ : Roster} {T : Wall.Shape ρ}

/-- Single-axis bearer payroll. -/
def Payroll (x : Pod T M) (X : PIT.Schedule M x.P.Yaw) (v : Viewer M) (n : ℕ) :=
  ∀ y, x.F.Sunray y → ∃ bat : Baton M, bat.Stock x.wharf.st y ∧
    ∀ {Y : Fin n → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E},
      bat.Paid x.wharf.st y f →
      Voucher x.wharf.st X y 0 f ∧
        RunsFee x.wharf.st x.wharf.st.Open (bareOffice x.F v).duo (bareHead x.F)
          y 0 (fun j => Op.ofStep (f j))

variable {x y' : Pod T M}

/-- Parades of earned receipts with two fixed schedules and a fixed hub price,
for every positive mask. -/
def Parade (r : Cab M P) (g : ℝ)
    (x y' : Pod T M) (X : PIT.Schedule M x.P.Yaw) (Y : PIT.Schedule M y'.P.Yaw) :=
  ∀ Ω, 0 < Worth.mass Ω Ω →
  ∃ (v : Arena T M) (p : Duo x y' v) (b : Booth (Worth.Mask S) (dial r) x y')
      (L : High v) (R : Crown v),
    v.wharf.st = r.wheel ∧
    ClearAt b Ω ∧ (b.bourse Ω).Valid p L R ∧
    Sleeve.Capsule (b.bourse Ω) p L X Y ∧
    ∀ j : ℚ, 0 < j → ∀ z, BoothWide P g j z → P.F.White z →
      (pivot P x y' z).Fits p j

variable {r : Cab M P} {g : ℝ} {X : PIT.Schedule M x.P.Yaw} {Y : PIT.Schedule M y'.P.Yaw}
    (parade : Parade r g x y' X Y)
    (good : P.Good) (clear : P.Clear g)
    (ladle : HasLadle r.U r.bare.lamp (Worth.Mask S))
    {j : ℚ} (pos : 0 < j) {c : CurtainFor r} (shines : Shines r c j)
    {wide : Qty → Prop} (ok : ∀ z, wide z → P.F.White z → BoothWide P g j z)
    {n : ℕ}

include parade good clear ladle pos shines ok

lemma Parade.redeems
    {W : Fin n → I → Tokens} {E : Battery M} {f : ∀ t, StepOp (W t) E}
    {w : Qty} (nn : 0 ≤ w)
    (pay : ∀ {v : Arena T M} {p : Duo x y' v} {L : High v}
      {b : Booth (Worth.Mask S) (dial r) x y'} {Ω : Worth.Mask S},
      Sleeve.Capsule (b.bourse Ω) p L X Y → Coupon (b.bourse Ω) p L (pivot P x y' w) f) :
    Redeems (station r) ((recipe r c j).wage wide) w 0 f := by
  intro z a pose A mark G mass _ pack
  let zz (t : Vtx n) := z + level t • w
  have hop s t (e : Edge s t) : zz t = zz s + w := by
    dsimp [zz]
    rw [e.level,add_smul,one_smul,← add_assoc]
  have white t : P.F.White (zz t) := (packed_swell pack t).white
  have bw t := ok _ (pose t).1 (white t)
  apply shines.honors (k := mass) ladle
  · refine ⟨fun t => ⟨_, packed_swell pack t⟩, ?_⟩
    intro s t e
    exact (le_add_of_nonneg_right nn).trans_eq (hop _ _ e).symm
  · exact fun t => snow_of_clear good clear pos (white t) (bw t).i (bw t).k
  intro Ω hΩ
  obtain ⟨v,p,b,L,R,station_eq,ct,val,cap,fits⟩ := parade Ω hΩ
  apply prize_of_coupon (m := mark) (c := mass) good ct val pos (pay cap) _
    (fun t => (white t).supports) (fun t => fits j pos _ (bw t) (white t)) hop
  rw [station_eq]
  exact pack.repad (p := 2) (by decide) _

lemma Parade.mint_left (e : x.F = P.X) (roll : Payroll x X r.bare n) :
    BareMint (station r) x.wharf.st r.bare (recipe r c j) wide n := by
  intro w hw
  obtain ⟨bat,stock,pay⟩ := roll w hw
  refine ⟨bat,stock,?_⟩
  intro _ _ _ h
  obtain ⟨u,runs⟩ := pay h
  refine ⟨runs, parade.redeems good clear ladle pos shines ok hw.nonneg ?_⟩
  intro _ _ _ _ _ cap
  rw [pivot_left good (e ▸ hw.supports)]
  exact cap.left u

lemma Parade.mint_right (e : y'.F = P.Y) (roll : Payroll y' Y r.bare n) :
    BareMint (station r) y'.wharf.st r.bare (recipe r c j) wide n := by
  intro w hw
  obtain ⟨bat,stock,pay⟩ := roll w hw
  refine ⟨bat,stock,?_⟩
  intro _ _ _ h
  obtain ⟨u,runs⟩ := pay h
  refine ⟨runs, parade.redeems good clear ladle pos shines ok hw.nonneg ?_⟩
  intro _ _ _ _ _ cap
  rw [pivot_right good (e ▸ hw.supports)]
  exact cap.right u

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
