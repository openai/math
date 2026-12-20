/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Span.Duotone
public import OAI.NumberTheory.RankCircuits.Pas.Span.Underpass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096
namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive}
namespace Duo
open Shore
variable {F : Cab z} (D : Duo F) {H : Slot} {p : HPrime}
local notation "γ" => z.main.G.res gS.v
local notation "Ω" => z.main.G
variable (hs : H.Good gS) (hp : InPacket p) (i : Shore)

local notation "R(" j ")" => Shore.hold j z hs hp

def level (hs : H.Good gS) (hp : InPacket p) (i : Shore) (x : ℝˢ) : (Ω).R :=
  let h := i.hold z hs hp
  h.vaulted.room.ribbon (D.first.launch h.landing) (D.second.launch h.landing) x /
    (Ω).res (spaceDeep H p)

lemma regular : Legal (D.level hs hp i) := by unfold level; legal

lemma climbed :
    D.level hs hp i H.b - D.level hs hp i H.a =ₐ[γ] D.reach R(i) ^ 2 := by
  dsimp only [level]
  rw [← sub_div,Station.Room.jump,D.first.reach_eq,D.second.reach_eq]
  have m := D.reach_mod R(i)
  have v := (i.volume z hs hp).mul_left (show D.reach R(i)^2 ≼ₐ[γ] 1 by trop only [m])
  rw [mul_one,← mul_div_assoc] at v
  unfold reach at v ⊢
  nth_rw 1 [Flag.nd_sq_chord,div_mul_cancel₀ _ (volumeUnit_pos _).ne'] at v
  exact v

def steepness (hs : H.Good gS) (hp : InPacket p) (i : Shore) (T : Slot) :=
  (D.level hs hp i T.b - D.level hs hp i T.a) / (Ω).res (spanFrac T H)

variable {L T : Slot} {k : ℕˢ} (a : Arrival z L T H p k)


lemma steep_sandwich (w : L.t = lampWidth) :
    D.steepness hs hp inside T ≤ₐ[γ] D.highSq a hp ∧
    D.highSq a hp ≤ₐ[γ] D.steepness hs hp outside T := by
  obtain ⟨l,u⟩ := a.sandwich hp w
  dsimp only [steepness,level,highSq]
  rw [← sub_div, ← sub_div, div_div,div_div,mul_comm,
    a.nominal_res hp w, Flag.nd_sq_chord,Voice.high,Voice.high,← Hom.energy_eq]
  have div {x y} (e : x ≤ₐ[(Ω).res pin.v] y) :
      x / (z.main.Lens L T p).volumeUnit ≤ₐ[γ] y / (z.main.Lens L T p).volumeUnit := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have m : (z.main.Lens L T p).volumeUnit⁻¹ ≼ₐ[(Ω).res pin.v] 1 := by
      rw [a.unit_lens,a.dim_lens]
      rtrop only [a.sized]
    have t := e.mul_right_nonneg (inv_nonneg.mpr (volumeUnit_pos _).le) m
    trop only [t,show (γ) ≼ₐ[(Ω).res pin.v] 1 by rtrop only]
  exact ⟨div ((R(inside)).vaulted.room.inner
      (D.first.ignited R(inside)) (D.second.ignited R(inside)) a.sub a.pair (.of_le l)),
    div ((R(outside)).vaulted.room.outer
      (D.first.ignited R(outside)) (D.second.ignited R(outside)) a.sub a.pair (.of_le u))⟩


omit [PlaceAPI] in
lemma _root_.OAI.NumberTheory.RankCircuits.Pas.root_ale {G : Scale} {x y r : G.R}
    (h : x^2 ≤ₐ[r] y^2) (n : 0 ≤ y) : x ≤ₐ[r] y := by
  have h' := Spill.root n zero_le_one (show x^2 ≤ₐ[r] 1*y^2 by rwa [one_mul])
  have s : (1:G.R).sqrt = 1 := by cash [Scale.R.sqrt_props (1:G.R)]
  rwa [s,one_mul] at h'

/-- Remote motion comparison on a low width tile. -/
theorem downgrade (q : D.signal H p) (j : Jump p k)
    {u v} (b : D.Backed u v) :
    ∃ L T, Arrival z L T H p k ∧
      (D.tag k).reach R(inside) ≤ₐ[γ] D.cold u v L := by
  let C := D.tag k
  obtain ⟨T,r,e⟩ := seek_bar (C.regular hs hp inside) hs
  obtain ⟨L,a,w⟩ := r.arrive z hs hp j
  have s : C.reach R(inside) ^ 2 ≤ₐ[γ] D.cold u v L ^ 2 := calc
    _ =ₐ[γ] _ := (C.climbed hs hp inside).symm
    _ ≤ C.steepness hs hp inside T := (le_div_iff₀' a.stride_pos).mpr e
    _ ≤ₐ[γ] _ := (C.steep_sandwich hs hp a w).1
    _ =ₐ[γ] _ := (D.cross a hp q).symm
    _ ≤ₐ[γ] _ := D.low_cold a hp b
  exact ⟨L,T,a, root_ale s (nd_nonneg ..)⟩

variable {H' : Slot}

private lemma high_thick {T'} (a' : Arrival z L T' H' p k) (le : T ≤ T')
    (q : D.signal H p) (q' : D.signal H' p) :
    D.highSq a hp ≤ₐ[γ] D.highSq a' hp := by
  rw [← D.untag (k:ℤˢ)]
  let C := D.tag (-(k:ℤˢ))
  exact (C.cross a hp q).symm.le.trans
    ((C.low_thick a hp a' le).trans (C.cross a' hp q').le)

/-- Thickening while moving from inner to outer shore. -/
theorem deepen (q : D.signal H p) (hs' : H'.Good gS) (q' : D.signal H' p)
    (band : H.I = H'.I) (le : H.t ≤ H'.t) :
    D.reach R(inside) ≤ₐ[γ] D.reach (outside.hold z hs' hp) := by
  let f := D.level hs hp inside
  let g := D.level hs' hp outside
  have lf : Legal f := D.regular hs hp inside
  have lg : Legal g := D.regular hs' hp outside
  obtain ⟨T,r,e⟩ := seek_bar (f:=fun x => f x - g x) (by legal) hs
  obtain ⟨L,a,w⟩ := r.arrive z hs hp (Jump.stdTag hp (j:=1) (by decide))
  obtain ⟨T',r',u⟩ := r.reprint band
  have a' := a.replay hs' r' u
  have l : T ≤ T' := by
    rw [Slot.le_def,r.1.t,r'.1.t,u,HB.subset]
    exact ⟨⟨le_rfl,le_rfl⟩,le⟩

  have b : D.steepness hs hp inside T ≤ₐ[γ] D.steepness hs' hp outside T' :=
    (D.steep_sandwich hs hp a w).1.trans
      ((D.high_thick hp a a' l q q').trans (D.steep_sandwich hs' hp a' w).2)
  have c : f H.b - f H.a - (g H'.b - g H'.a) ≤
      D.steepness hs hp inside T - D.steepness hs' hp outside T' := by
    rw [steepness,steepness,← spanFrac_eq r.1 r'.1 band u,← sub_div,
      le_div_iff₀' a.stride_pos]
    unfold Slot.a Slot.b
    rw [← band,← u]
    rw [sub_sub_sub_comm (f H.b),sub_sub_sub_comm (f T.b)]
    exact e
  apply root_ale _ (D.reach_nonneg _)
  refine (D.climbed hs hp inside).symm.le.trans (AlmostLE.trans ?_ (D.climbed hs' hp outside).le)
  unfold f g at c
  trop -triggers only [b,c]
