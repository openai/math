/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Shade.Black

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096


namespace Ink

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (u : V.Aut)

lemma nd_act (X Y : V.Flag) : (u • X).nd (u • Y) = X.nd Y := u.nd_move ..

lemma act_add (X Y : V.Flag) : u • (X + Y) = u • X + u • Y := u.move_add ..

lemma act_scale (X : V.Flag) (a m) :
    u • X.scale a m = (u • X).scale a m := u.move_scale ..

private lemma fixed_conj (b : V.Aut) {X : V.Flag} (hb : b • X = X) (h : u • X = X) :
    (b * u * b⁻¹) • X = X := by rw [mul_smul, inv_smul_eq_iff.mpr hb.symm,mul_smul,h,hb]

end Ink

variable {z : Archive} {s : Slot} {p : HPrime} {m : ℕˢ} {D : Rotor z.Spect m} {t : ℝˢ}

namespace Ink.Shot

variable (h : Shot z s p)
include h

local notation "snap" => lens z s p
local notation "P" => lens z s p (z.main.rampX s)
local notation "hot" => Film z s p


variable (T : Torch z)

def grip (k r : Shift z.Spect) : (hot).Aut :=
  (h.deck.yaw T k)⁻¹ * h.deck.gun T r

lemma grip_ramp (k r) : h.grip T k r • P = P := by
  have wind {u} (hu : Cooled p u) : h.deck.wind T u • P = P := by
    apply Flag.Via.fixed
    rw [h.deck.wind_hom T hu]
    exact h.ramp (hu.unitLocal T h.deck.test).1
  rw [grip,mul_smul,h.deck.gun_eq,h.deck.yaw_eq,
    wind (T.rock_cooled h.deck.test _), inv_smul_eq_iff,
    wind ((T.pivot_safe _).cooled h.deck.test)]

lemma grip_stripe (k r) {f : Paint z.Spect} (pf : Printable z.main.G f) :
    h.grip T k r • h.deck.helm.stripe f = h.deck.helm.stripe f := by
  have wind {u} (hu : Cooled p u) :
      h.deck.wind T u • h.deck.helm.stripe f = h.deck.helm.stripe f := by
    apply h.deck.covers.stripe_fixed pf
    intro c
    refine h.deck.wind_harmonic T hu hu ?_
    unfold Harmonic; standardize
    intro i j ne
    by_cases e : i = j
    · simp [e]
    · simp [e] at ne
  rw [grip,mul_smul,h.deck.gun_eq,h.deck.yaw_eq,
    wind (T.rock_cooled h.deck.test _), inv_smul_eq_iff,
    wind ((T.pivot_safe _).cooled h.deck.test)]

variable [PlaceAPI]

structure Key (D : Rotor z.Spect m) (o : Orders z.Spect) (r : Shift z.Spect)
    (u : (hot).Aut) : Prop where
  bump : (u • snap (D.sorted z s o)).nd (snap (D.gate T s)) ≺ 1
  ramp : u • P = P
  stripe (f) : Printable z.main.G f → D.ordered o f →
    u • snap ((z.helm s).stripe f) = snap ((z.helm s).stripe f)
  lamp (F : Cab z) {q : HParam} : NS q →
    let X := h.grip T D.k r • snap (F.lamp s q)
    (u • X).nd X ≺ 1

lemma key (v : D.Valid t) (w : D.Sized) (large : p.num * depth z s p ≺ m * D.θ)
    {r} (per : D.Periodic p r) {o} (ho : hpFree D.strip o) :
    ∃ u, h.Key T D o r u := by
  obtain ⟨u,A,seat,code,fixed⟩ := h.seats v w ho
  let b := h.grip T D.k r
  refine ⟨b * u * b⁻¹, ?_, fixed_conj u b (h.grip_ramp ..) (h.seat_ramp seat), ?_, ?_⟩
  · have sort : b • snap (D.sorted z s o) = snap (D.sorted z s o) := by
      rw [h.sorted v,act_add,act_scale,h.grip_ramp,h.grip_stripe _ _ _ (v.ink _)]
    rw [mul_smul, inv_smul_eq_iff.mpr sort.symm,mul_smul,code]
    unfold b grip
    rw [mul_smul,
      ← nd_act (h.deck.yaw T D.k), smul_inv_smul,h.gate]
    exact h.blackout v w T per large
  · intro f pf ord
    rw [h.stripe pf]
    exact fixed_conj u b (h.grip_stripe _ _ _ pf) (fixed f pf ord)
  · intro F q hq
    dsimp only
    rw [mul_smul,inv_smul_smul,mul_smul,nd_act]
    exact h.seat_lamp F hq seat
