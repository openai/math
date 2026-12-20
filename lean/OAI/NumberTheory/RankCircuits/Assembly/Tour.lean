/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Clutch
public import OAI.NumberTheory.RankCircuits.Assembly.Scoreboard
public import OAI.NumberTheory.RankCircuits.Assembly.Postage
public import OAI.NumberTheory.RankCircuits.Echo.Dancehall

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

namespace Cab
open ScaleSeq St Filter SQ Eng Collision

variable {F : Cab z} {G : Gear z.rankR} {K : ℝ}

variable {I E : Type} (L : Layout I E) {ε : ℝˢ}
local notation "ι" => z.main.G.ofReal
local notation "Q" j:max => L.board z j ε

variable [Fintype I] [Fintype E] {ξ : ℝˢ} (M : Compass F ξ ε)
    (j : L.d.Run) (χ : Window.Color)

/-- Collision result with clean courses. -/
def TourStop :=
  Dividend M L j χ ∧
  ∃ r : (Q j).Routes z.torque E,
    (∀ i, TestPrime z.E (r.edge i).p) ∧
    std (L.d.load j ^ 2 * L.reward M.tracks χ) ≤ₐ[2]
      (r.reward (L.center F j ε) (L.ideals F j ε χ)).val / ε ^ 2

/-- Main game receipt. -/
structure Tour (G : Gear z.rankR) (K : ℝ) (R : (Q j).Flags) : Prop where
  invite (i) : Invite L.d (L.slot i) F j (R i)
  wins (T : (Q j).Flags) (tap : ∀ i, Tap L.d (L.slot i) j (R i) (T i))
      (near : ∀ i, ((T i).nd (target L.d (L.slot i) F χ ε j)).val ≺ ε) :
    Capped (ι (L.d.tag j) *
      ∑ i, ι (L.slot i).buy * F.score L.d (L.slot i) G ε j (R i) (T i))
      (G.charge * L.d.rush j + L.d.pulse j * (K * L.blemish) +
        L.d.load j ^ 2 * (L.cover + K * L.error z.E.θ - L.reward M.tracks χ))


omit [PlaceAPI] in
private lemma debit {x y : ℝˢ} {s t} (h : Capped (x+y) s) (g : std t ≤ₐ[2] y) :
    Capped x (s-t) := by
  change _ ≤ₐ[2] std s at h
  change _ ≤ₐ[2] std (_ - _)
  rw [std_sub]
  trop only [h,g]

theorem Clutch.tour [Soundness] [Engine] [Tight] [Setup.Resonance]
    (leg : L.Legal (airspace z)) (c : F.Clutch G ε K) (d : TourStop L M j χ) :
    ∃ R, Tour L M j χ G K R := by
  obtain ⟨D,r,route,get⟩ := d
  let q : Strip := ⟨0,1/10,1,1,2000,1, by norm_num,le_rfl,zero_lt_one,zero_lt_one,
    by norm_num, Or.inl rfl⟩
  let m := F.seal L.d q j c.pace.eps
  obtain ⟨ideal,echo⟩ := D.resonance leg (F.dawn_ret (ns_std (G.east 0)))
    ((std_strictMono (zero_lt_one.trans_le G.hm)).le) (by trop only) c.hoard.sectionFloor
  obtain ⟨_,ec,v,R,a⟩ := (echo.and (c.prize L q j leg)).exists
  let X := m.localFlags (F.lamps (G.east 0) (Q j))
  let S := m.localFlags (L.ideals F j ε χ)
  have stamp (i) : m.atSlot ((Q j).s i) = F.mark L.d (L.slot i) (j.val+1) ε _ := by
    unfold m
    rw [main_seal _ _ _ _ _ (L.slot i)]
  have start (i) : F.starting L.d (L.slot i) G ε j = X i := by
    unfold X Marker.localFlags; rw [stamp]; rfl
  have rest (i) : F.resting L.d (L.slot i) ε j = m.localFlags (L.center F j ε) i := by
    unfold Marker.localFlags; rw [stamp]; rfl
  have endpt (i) : S i = target L.d (L.slot i) F χ ε j := by
    unfold S Marker.localFlags; rw [stamp]; rfl

  refine ⟨R,fun i => ⟨(a.box i).fits (by trop only),by rw [rest]; exact a.near i⟩,
    fun T t n => ?_⟩
  have prize := a.pay r _ S (ideal.mark m v) (ec.mark m v) T
    (fun i => (t i).eased c.pace) (fun i => by rw [endpt]; exact n i)
  rw [reward_seal r route] at prize

  simp only [score,ending,start]
  apply (L.play_covers c.pace G j X R T).capped
  have bill := ((Capped.refl (G.charge * L.d.rush j)).add
    (L.echo_bill z c.pace K c.big j)).add (L.dot_bill z c.pace K c.fee j)
  exact (debit (bill.down prize) get).mono (by apply le_of_eq; ring)
