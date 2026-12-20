/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Shade.Film
public import OAI.NumberTheory.RankCircuits.Torque.Shade.Pair
public import OAI.NumberTheory.RankCircuits.SQ.ND

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096


lemma HX.Obj.Flag.Via.tiny_nd {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X : V.Flag}
    (u : V.Aut) {e : ℝˢ} {me : G.Mod e} (tiny : e ≺ 1) (box : X.box 2)
    (h : X.Via u.hom (X.shift e me)) : (u • X).nd X ≺ 1 := by
  rw [Flag.smul_eq]
  have nn : 0 ≤ (u.move X).over X := over_nonneg ..
  have nd : (u.move X).nd₁ X ≺ 1 := by
    have eq : X.over (u.move X) = (u.move X).over X := by
      rw [over_eq,over_eq,sup_comm,u.tr_move]
    rw [nd₁_eq,d₁,eq]
    have le : u.move X ≤ X.shift e me := by
      intro t; rw [Iso.cut_move]; exact h t
    rtrop only [nn,tiny, over_le_of_le_shift le,V.dim_nonneg,V.dim_le_volumeUnit,V.volumeUnit_pos]
  rtrop only [nd,Flag.box.nd_sq (box.move u) box (by trop) (by trop)]

variable {z : Archive} {s : Slot} {p : HPrime} {m : ℕˢ} {D : Rotor z.Spect m} {t : ℝˢ}

namespace Ink.Shot

variable (h : Shot z s p)
include h

local notation "snap" => lens z s p
local notation "P" => lens z s p (z.main.rampX s)
local notation "hot" => Film z s p


variable (v : D.Valid t) (w : D.Sized)
include v w

def decoder : (hot).Aut :=
  ⟨_, (h.seated (v.decode_encode w)).1⟩

lemma decoded :
    h.decoder v w • snap (D.plain z s) = snap (D.sorted z s (natural _)) := by
  rw [h.plain v w, ← mul_smul]
  apply Flag.Via.fixed
  rw [Iso.hom_mul, h.sorted v]
  change Flag.Via _ (h.deck.helm.seat D.decode * h.deck.helm.seat D.encode) _
  rw [← h.deck.covers.mul trivial trivial, v.decode_encode w]
  apply Flag.Via.plus ((h.ramp (z.hitch_ok _ _)).resize _ _)
  apply h.deck.covers.stripe_order (v.ink _) (v.ink _)
  standardize
  intro i j ne
  by_cases e : i = j
  · exact le_of_eq (by rw [e])
  · simp [e] at ne

variable (T : Torch z) {r : Shift z.Spect}
variable (per : D.Periodic p r)
include per

lemma curtain {e : ℝˢ} (he : ∀ i j,
    hval (D.index i) ≤ hval (D.index j) + p.nat * depth z s p →
    D.paint (natural _) j - D.paint (natural _) i ≤ e)
    (me : z.main.G.Mod e) :
    (snap (D.sorted z s (natural _))).Via
      (h.decoder v w * h.deck.gun T r * h.code v w).hom
      ((snap (D.sorted z s (natural _))).shift e me) := by
  have gun := ((T.rock_cooled h.deck.test r).unitLocal T h.deck.test).1
  have lx := (z.hitch_ok p D.decode).mul gun
  have en := z.hitch_ok p D.encode
  have ok := lx.mul en
  rw [h.sorted v,Flag.plus_comm,← Flag.shift_add,Iso.hom_mul,Iso.hom_mul,h.deck.gun_hom]
  change Flag.Via _ ((h.deck.spin _ * h.deck.spin _) * h.deck.spin _) _
  rw [← h.deck.spin_mul (z.hitch_ok _ _) gun, ← h.deck.spin_mul lx en]
  refine Flag.Via.plus ?_ ((h.ramp ok).resize _ _)
  intro x
  rw [Flag.cut_shift]
  apply h.deck.covers.curtain (v.ink _) (v.ink _)
  unfold Board.mask
  rw [h.deck.seat_eq,h.deck.seat_eq,← h.deck.spin_mul ok (z.hitch_ok _ _)]
  rw [← h.deck.spin_mul (z.hitch_ok _ _) (ok.mul (z.hitch_ok _ _)), ← h.deck.spin_zero]
  apply Deck.spin_clip h.kill
    ((z.hitch_ok _ _).mul (ok.mul (z.hitch_ok _ _))) .zero
  refine Rotor.blackout_local v w per T gun _ ?_
  standardize with he
  intro i j a b
  simp at a b he
  by_contra! hh
  linarith [he i j hh.le]

lemma blackout (large : p.num * depth z s p ≺ m * D.θ) :
    (h.deck.gun T r • snap (D.plain z s)).nd (snap (D.plain z s)) ≺ 1 := by
  let e : ℝˢ := (((p.nat * depth z s p : ℕˢ):ℝˢ) / m + 1 / comb) / D.θ
  have tiny : e ≺ 1 := by
    unfold e; push_cast
    unfold HPrime.num at large
    trop only [large,v.pos,v.θ_inv]
  rw [← (h.decoder v w).nd_move, ← Flag.smul_eq, ← Flag.smul_eq, h.decoded v w,
    h.plain v w, ← mul_smul, ← mul_smul]
  apply Flag.Via.tiny_nd _ (me := by trop only [tiny]) tiny
  · rw [h.lens_eq]
    exact ((v.sorted_box h.live _).mono (by trop only [v.a])).map _
  · refine h.curtain v w T per (fun i j l => ?_) _
    exact v.paint_budget _ j i (by rwa [D.pos_natural])
