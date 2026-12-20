module
-- OAI.NumberTheory.EllipticRank changes: whirr via Ukulele.

public import OAI.NumberTheory.RankCircuits.Harp.Sound

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous HX Arena Harp
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

/-- Sharp spectral hom, for lines not necessarily vivid. -/
def whirr (u : Line z.E) : z.Z.carrier.End :=
  z.packed (awaken z.E (play u))

@[legal] theorem legal_whirr : Legal z.whirr := by unfold whirr; legal

@[simp] theorem whirr_zero : z.whirr 0 = 0 := by
  rw [whirr,play_zero,(awaken_clone _).zero]
  exact z.packed_zero

theorem whirr_one : z.whirr 1 = Hom.id _ := by
  rw [whirr,play_one,(awaken_clone _).one]
  exact z.packed_one

variable {u v : Line z.E}

omit [z.Ukulele] in
theorem cheap_play (a : Soft u) : heightS.Mod (NF.price (awaken z.E (play u))) :=
  (awaken_clone _).price_mod a.price

theorem whirr_add (a : Soft u) (b : Soft v) :
    z.whirr (u+v) = z.whirr u + z.whirr v := by
  rw [whirr,play_add,(awaken_clone _).add]
  exact z.packed_add (z.cheap_play a) (z.cheap_play b)

theorem whirr_neg (a : Soft u) : z.whirr (-u) = -z.whirr u :=
  eq_neg_of_add_eq_zero_left (by
    rw [← z.whirr_add a.neg a, show -u+u = 0 by standardize; simp, whirr_zero])

theorem whirr_mul (a : Soft u) (b : Soft v) :
    z.whirr (u*v) = (z.whirr u).comp (z.whirr v) := by
  rw [whirr,play_mul,(awaken_clone _).mul]
  exact z.packed_mul (z.cheap_play a) (z.cheap_play b)

/-- Noise (spectral leakage). -/
def noise (u : Line z.E) (X Y : z.Z.Pt) : topS.R := X.leak (z.whirr u) Y

@[legal] theorem legal_noise : Legal z.noise := by unfold noise; legal

@[cash_rule rhs, trop_trigger noise]
theorem noise_nonneg (u X Y) : 0 ≤ z.noise u X Y := X.leak_nonneg _ Y

theorem noise_sound (a : Vivid u) (X Y) :
    z.noise u X Y = (z.sound u X).owe Y 0 := by
  rw [noise,whirr,← z.pilotZ_hom a.audition.awaken]
  exact Arena.Obj.leak_eq_owe (V := z.Z) (W := z.Z) _ rfl X Y

@[simp] theorem noise_zero (X Y) : z.noise 0 X Y = 0 := by simp [noise]

@[simp] theorem noise_one (X Y) : z.noise 1 X Y = X.owe Y 0 := by
  rw [noise,whirr_one]
  exact X.leak_id Y

@[simp] theorem noise_shift (u X Y k) : z.noise u (X.shift k) (Y.shift k) = z.noise u X Y :=
  X.leak_shift _ Y k

theorem noise_mono (u) {X Y X' Y'} (s : X ≤ X') (t : Y' ≤ Y) :
    z.noise u X Y ≤ z.noise u X' Y' := Pt.leak_mono _ s t

theorem noise_triangle (u X Y X' Y') :
    z.noise u X Y ≤ X.owe X' 0 + z.noise u X' Y' + Y'.owe Y 0 :=
  X.leak_triangle _ Y X' Y'

theorem noise_add (a : Soft u) (b : Soft v) (X Y) :
    z.noise (u+v) X Y ≤ z.noise u X Y + z.noise v X Y := by
  rw [noise,z.whirr_add a b]
  exact X.leak_add _ Y _

theorem noise_neg (a : Soft u) (X Y) : z.noise (-u) X Y = z.noise u X Y := by
  rw [noise,z.whirr_neg a]
  exact X.leak_neg _ Y

theorem noise_mul (a : Soft u) (b : Soft v) (X Y W) :
    z.noise (u*v) X W ≤ z.noise u X Y + z.noise v Y W := by
  rw [show u*v = v*u by standardize; exact mul_comm ..,noise,z.whirr_mul b a]
  exact X.leak_comp _ Y _ W

/-- Transmission (zero leakage) by soft line. -/
structure Transmits (u : Line z.E) (X Y : z.Z.Pt) : Prop where
  soft : Soft u
  noise : z.noise u X Y = 0

theorem transmits_sound (a : Vivid u) (X Y) :
    z.Transmits u X Y ↔ z.sound u X ≤ Y := by
  have e : z.noise u X Y = 0 ↔ z.sound u X ≤ Y := by
    rw [z.noise_sound a,Pt.owe_eq_zero,Pt.shift_zero]
  exact ⟨fun h => e.mp h.noise,fun h => ⟨a.soft,e.mpr h⟩⟩

namespace Transmits

variable {z} {X Y W : z.Z.Pt}

theorem mono (h : z.Transmits u X Y) {X' Y'} (s : X' ≤ X) (t : Y ≤ Y') :
    z.Transmits u X' Y' :=
  ⟨h.soft,by cash [z.noise_mono u s t,h.noise]⟩

theorem shift (h : z.Transmits u X Y) (k) : z.Transmits u (X.shift k) (Y.shift k) :=
  ⟨h.soft,by rw [noise_shift,h.noise]⟩

theorem zero : z.Transmits 0 X Y := ⟨soft_zero,z.noise_zero X Y⟩

theorem one (e : X ≤ Y) : z.Transmits 1 X Y := (z.transmits_sound .one X Y).mpr (by simpa)

theorem add (h : z.Transmits u X Y) (g : z.Transmits v X Y) :
    z.Transmits (u+v) X Y :=
  ⟨h.soft.add g.soft,by cash [z.noise_add h.soft g.soft X Y,h.noise,g.noise]⟩

theorem neg (h : z.Transmits u X Y) : z.Transmits (-u) X Y :=
  ⟨h.soft.neg,by rw [z.noise_neg h.soft,h.noise]⟩

theorem mul (h : z.Transmits u X Y) (g : z.Transmits v Y W) :
    z.Transmits (u*v) X W :=
  ⟨h.soft.mul g.soft,by cash [z.noise_mul h.soft g.soft X Y W,h.noise,g.noise]⟩

theorem comp (h : z.Transmits u Y W) (g : z.Transmits v X Y) :
    z.Transmits (u*v) X W := by
  rw [show u*v = v*u by standardize; exact mul_comm ..]
  exact g.mul h

end Transmits
end OAI.NumberTheory.RankCircuits.Archive
