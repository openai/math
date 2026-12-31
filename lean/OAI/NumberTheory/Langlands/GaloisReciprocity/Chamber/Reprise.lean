module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Station
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Balance
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.SupplyFrame
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.Cost
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Refrain
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Sample

/-!
# Two station tests

Two probes record the bill and its decrease; these bisect on slots
and a forum retaining the probe values transports the refrain.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
variable {E : Type} [Field E] [NumberField E] {m : Modem E}

namespace Station
variable {s : Scale} (r : Station m s) (q : Side)

def test : Probe r.g r.a.A :=
  ⟨_, r.d, (r.drum q).sparkle ∘ r.strike q⟩

def again : Probe r.g r.a.A :=
  ⟨_, r.d + (r.drum q).minus, (r.test q).F⟩

variable {P : Season m} {r} (v : r.Valid P)
namespace Valid
include v

lemma bill_eq (b) : r.bill q b =
    (r.test q).slot r.a.y .low b - r.d.pair (r.drum q).minus :=
  (v.drum q).bill_eq _ (v.low_rank b)

lemma dim_eq (b) : r.dim q b =
    (r.test q).slot r.a.y .low b - (r.again q).slot r.a.y .low b + 1 :=
  (v.drum q).dim_eq _ (v.low_rank b)

lemma bill_bisects : Bisects (r.bill q) := by
  rw [funext (v.bill_eq q)]
  exact ((r.test q).bisects v.sound.toSlotLaw _).sub' (fun _ => by ring)

lemma dim_bisects : Bisects (r.dim q) := by
  rw [funext (v.dim_eq q)]
  exact (((r.test q).bisects v.sound.toSlotLaw _).sub'
    ((r.again q).bisects v.sound.toSlotLaw _)).add (fun _ => by ring)

variable {q} {b : Box} {u : Forum r.g}

omit v in
def ExactAt (s : Scale) {g} {A} (y : g.F.board.Flag A)
    (b : Box) (u : Forum g) (t : Probe g A) : Prop :=
  |t.slot y .low b - u.cost y 0 t| ≤ 1/s.M

open Player

lemma on_slot (mid : s.Mid b) (hu : u.Valid s q b) (hp : u.p ∈ P.S)
    (quiet : ∀ j : Beats P.n, r.tolls q u j ≤ 2/s.M)
    (e : ExactAt s r.a.y b u (r.test q)) (e' : ExactAt s r.a.y b u (r.again q)) :
    r.dim q b ≤ (4*P.n+3)/s.M ∧ (q = .low → r.bill q b ≤ s.M^57) := by
  obtain ⟨bl,dl⟩ := v.refrain mid hu hp quiet
  have rank : (u.stage r.a.y).rank = 1 := hu.rank
  rw [(v.drum q).bill_eq _ rank] at bl
  rw [(v.drum q).dim_eq _ rank] at dl
  rw [v.dim_eq, v.bill_eq]
  have hi := (abs_le.mp e).2
  constructor
  · change u.cost r.a.y 0 (r.test q) - u.cost r.a.y 0 (r.again q) + 1 ≤ _ at dl
    rw [show (4*P.n+3)/s.M = (4*P.n+1)/s.M + 1/s.M + 1/s.M by ring]
    linarith only [hi, (abs_le.mp e').1,dl]
  · intro h
    specialize bl h
    change u.cost r.a.y 0 (r.test q) - r.d.pair _ ≤ _ at bl
    have w : 1/s.M ≤ 1 := div_le_self zero_le_one v.mp
    have a : 1 ≤ s.M^56 := one_le_pow₀ v.mp
    rw [pow_succ' _ 56]
    linarith only [hi,bl,w,a,mul_le_mul_of_nonneg_right v.big (zero_le_one.trans a)]

end Valid
end Station

variable {I : Type} {U : UFrame I} {s : Frame U}

namespace Network.Valid

variable {z : Network m s} (v : z.Valid)
include v

lemma tame : s.Tame (fun i => (z.r i).d) := by
  refine ⟨_, woven_mod s, soft_hum ?_⟩
  filter_upwards [v.valid] with i vi
  obtain ⟨a,m,g⟩ := vi.organ.hum
  exact ⟨a,m.trans (pow_le_pow_right₀ vi.mp (by decide)),g⟩

lemma test (q) : s.Test (fun i => (z.r i).test q) := by
  refine ⟨v.tame, _, woven_mod s, fun a => soft_hum ?_⟩
  filter_upwards [v.valid] with i vi
  refine ⟨1,one_le_pow₀ vi.mp,?_⟩
  change Hum ((z.r i).drum q |>.sparkle _) _
  exact (((vi.drum q).hi.run _).run _)

lemma again (q) : s.Test (fun i => (z.r i).again q) := by
  have low : s.Tame (fun i => ((z.r i).drum q).minus) := by
    refine ⟨_, woven_mod s, soft_hum ?_⟩
    filter_upwards [v.valid] with i vi
    exact ⟨1,one_le_pow₀ vi.mp,(vi.drum q).lo⟩
  exact ⟨tame_add v.tame low,(v.test q).2⟩

end Network.Valid

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

/-! Chamber recurrence on slots. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Analysis.Langlands
open Pitch _root_.Filter
variable {I : Type} {U : UFrame I} {s : Frame U}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {z : Network m s}

lemma tiny {f : I → ℝ} (h : Negligible s.M (U.cls f)) :
    ∀ᶠ i in U.f, |f i| ≤ 1/(s i).M := by
  growth unfold [Frame.M] [h, s.huge]

lemma leak {f g : I → ℝ} (h : s.CostLE (U.cls f) (U.cls g))
    (b : ∀ᶠ i in U.f, g i ≤ 1/(s i).M) :
    ∀ᶠ i in U.f, f i ≤ 2/(s i).M := by
  have h' : Negligible s.M (U.cls fun i => max (f i - g i) 0) := h
  filter_upwards [tiny h', b] with i a b
  rw [show (2:ℝ) = 1+1 by norm_num, add_div]
  exact (sub_le_iff_le_add.mp ((le_max_left ..).trans (abs_le.mp a).2)).trans
    (add_le_add le_rfl b)

lemma remote {P : Season m} {t : Scale} {r : Station m t} (v : r.Valid P)
    {q : Side} {b : Box} (h : t.Remote q b) :
    (r.g.stage r.a.y (r.g.box q b)).motion r.d (r.strike q) ≤ 1/t.M := by
  cases q
  · exact v.muted.lo h
  · exact v.muted.hi h

namespace Network.Valid

open Player

variable (v : z.Valid) {q : Side} {b : I → Box}
include v

lemma quiet {u : ∀ i, Forum (z.g i)}
    (h : s.Return z.y q b u) :
    ∀ᶠ i in U.f, ∀ j : Beats z.n, (z.r i).tolls q (u i) j ≤ 2/(s i).M := by
  rw [eventually_all]
  intro j
  have hj : ∀ᶠ i in U.f, 2 ≤ tick j ∧ tick j ≤ (s i).m := by
    filter_upwards [v.valid] with i vi
    have : j.1.val < z.season.n := j.1.isLt
    have := vi.span
    unfold tick
    omega
  exact leak (h.motion (fun i => (z.r i).d) (fun i => (z.r i).strike q) v.tame hj)
    (by
      filter_upwards [v.valid,h.valid,hj] with i vi hi hz
      exact remote vi (hi.remote hz.1 hz.2))

variable [PrimeBalance] [Auxiliary]

lemma mini (q : Side) (mid : s.Mid b) (mn : s.Mini fun i => (b i).band) :
    ∀ᶠ i in U.f,
      (z.r i).dim q (b i) ≤ (4*z.n + 3) / (s i).M ∧
      (q = .low → (z.r i).bill q (b i) ≤ (s i).M^57) := by
  obtain ⟨u,h,p,e,e'⟩ := Auxiliary.get s z.g z.y q b (fun _ p => p ∈ z.S)
    (fun i => (z.r i).test q) (fun i => (z.r i).again q)
    (v.valid.mono fun _ vi => vi.sound) v.nesting v.budget v.ground mid mn
    (s.supply_cofinite q z.season.cof) (v.valid.mono fun _ vi => vi.good)
    (v.test q) (v.again q)
  filter_upwards [v.valid,mid,h.valid,p,v.quiet h,tiny e,tiny e'] with i vi mi hi pi qi ei ei'
  exact vi.on_slot mi hi pi qi ei ei'

lemma all_mini (q : Side) :
    ∀ᶠ i in U.f, ∀ b : Box, (s i).Mid b → (s i).Mini b.band →
      (z.r i).dim q b ≤ (4*z.n + 3) / (s i).M ∧
      (q = .low → (z.r i).bill q b ≤ (s i).M^57) := by
  have : Nonempty Box :=
    ⟨⟨⟨0,bandwidth,by norm_num [bandwidth],by norm_num [bandwidth]⟩,1,one_pos⟩⟩
  rw [U.eventually_forall]
  intro b
  rw [Ultrafilter.eventually_imp,Ultrafilter.eventually_imp]
  exact v.mini q

theorem reprises : z.Reprises := by
  filter_upwards [v.valid,v.all_mini .low,v.all_mini .high] with i vi lo hi
  constructor
  · intro b q m l
    obtain ⟨c,a,h,mn,e⟩ := (vi.dim_bisects q).mini _ l
    refine e.trans ?_
    cases q
    · exact (lo _ (m.subset a h) mn).1
    · exact (hi _ (m.subset a h) mn).1
  · intro b m l
    obtain ⟨c,a,h,mn,e⟩ := (vi.bill_bisects .low).mini _ l
    exact e.trans ((lo _ (m.subset a h) mn).2 rfl)
end Network.Valid

public theorem recurrence [PrimeBalance] [Auxiliary] : Recurrence where
  hit h := h.reprises

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
