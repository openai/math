module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Crystal.Tiltway
public import OAI.NumberTheory.RankCircuits.Crystal.Flywheel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Crystal.Deck

variable [PlaceAPI]

variable {s : Slot} (l : Low s)

include l in
lemma sticker_thrust (a r θ) :
    z.Sticker (z.thrust s a r θ) (fun i => spiral a (rodder s.a r θ i)) := by
  have : r = std true ∨ r = std false := by standardize; cases r <;> simp
  rcases this with rfl|rfl
  · rw [thrust_remote]
    convert z.sticker_lunge l .. using 1
    funext i
    simp [latch,rodder,slantOre,freq,rayOre,keel_remote]
  · rw [thrust_real]
    convert z.sticker_poolSlam l .. using 1
    have ne : std false ≠ std true := by standardize; decide
    funext i
    simp [rivet,rodder,slantOre,freq,rayOre,ne,keel_real]

@[internal] def vaults {E : EC.Env} {a b : Duet} (h : Adjacent a b)
    (u : ℝˢ) (f : Foot) :=
  opack fun i : Iris E => vault h (clutch u f i)

omit [PlaceAPI] in
@[legal] theorem legal_vaults (E) : Legal (@vaults E) := by
  legal_intro I a ha b hb h _hh u hu f hf
  obtain ⟨a,rfl⟩ := ha.internal
  obtain ⟨b,rfl⟩ := hb.internal
  obtain ⟨u,rfl⟩ := hu.internal
  obtain ⟨f,rfl⟩ := hf.internal
  exact plot_iff_legal.mpr
    (show IsInternal (fun i => @vaults E _ _ (h i) (u i) (f i)) from by is_internal).legal

/-- Hardware part of deck step map. Shared for step code f and slots. -/
def pulley (s : Slot) {a b : Duet} (h : Adjacent a b) (f : Foot) :=
  z.rally s (vaults h s.a f)

@[legal] theorem legal_pulley : Legal (@pulley z _) := by unfold pulley; legal

include l
variable {a b : Duet} (h : Adjacent a b) (f : Foot)

lemma sticker_pulley :
    z.Sticker (z.pulley s h f) (fun i => vault h (clutch s.a f i)) := by
  unfold pulley
  convert z.sticker_rally l _ using 1
  funext i; standardize; rfl

lemma pulley_motion (m : Move) :
    Commute (z.pulley s h f) (z.poolMotion s m) :=
  (z.sticker_pulley l h f).commute (z.sticker_poolMotion l m) fun _ _ => vault_move ..

omit l

/-- Pool action masks source duet. -/
def Veiled (s : Slot) (a : Duet) (c : (z.Pool s).Aut) :=
  ∃ P : Irises z.E ⟶ᵢ HPerm (Cell z.E),
    (∀ i : z.k.Iris, z.Stop s i.p → Shades a (P i) ∧ Terse (P i)) ∧
    z.Sticker c (fun i => steer (P i))

include l in
lemma pulley_veiled (θ) :
    z.Veiled s a (z.pulley s h f * z.thrust s a (src f) θ) := by
  let p (i : z.k.Iris) := vaultCell h (clutch s.a f i) * spin a (rodder s.a (src f) θ i)
  have e (i) : (opack p) i = p i := by standardize; rfl
  refine ⟨opack p,?_,?_⟩
  · intro i hi; rw [e]
    exact ⟨vault_shades h (motor_hoists i (z.pool_test l hi) ..) _,by brief⟩
  · convert (z.sticker_pulley l h f).mul (z.sticker_thrust l a (src f) θ) using 1
    funext i; rw [e]; exact steer_mul ..

end OAI.NumberTheory.RankCircuits.Archive
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous Square

variable {E : EC.Env} {a b : Duet} (h : Adjacent a b)

include h in
lemma spin_hush_disjoint (F : CoupleAut E) (v) :
    Commute (spin a F) (hush (thread b v)) := by
  change _ * _ = _ * _
  standardize with h
  change Wire.spin a F * Wire.hush (Wire.thread b v) = _
  rw [Wire.spin_hush, Wire.twirl_flat _ _ _ (Wire.block_ba h _)]
  rfl

@[internal] def tractor (u : ℝˢ) (f : Foot) (θ θ' : ℝˢ) (i : Iris E) :=
  (spin b (rodder u (dst f) θ' i))⁻¹ *
    (vaultCell h (clutch u f i) * spin a (rodder u (src f) θ i))

private lemma towing (U : CoupleEnd E) (F G : CoupleAut E) (v v' w)
    (hv : castCord G v = v') (hw : castCord F w = onCord U v') :
    let p := (spin b G)⁻¹ * (vaultCell h U * spin a F)
    p * (cellShift (thread a w) * hush (thread b v')) =
      cellShift (thread b v) * p := by
  dsimp only
  apply mul_left_cancel (a := spin b G)
  rw [← mul_assoc,mul_inv_cancel_left,← mul_assoc (spin b G),spin_thread,hv,mul_assoc _ (spin b G),
    mul_inv_cancel_left,mul_assoc,← mul_assoc (spin a F),spin_thread,hw,mul_assoc,
    (spin_hush_disjoint h F v').eq, ← mul_assoc (cellShift (thread a _)),
    ← mul_assoc, vault_send,mul_assoc]

lemma tractor_thread [PlaceAPI] (u f θ θ') (i : Iris E) (hp : TestPrime E i.p) (v) :
    let P := tractor h u f θ θ' i
    let U := motor i (hike E (gust E i.p) u f θ θ')
    P * (cellShift (thread a (onCord U v)) *
      hush (thread b (castCord (rodder u (dst f) θ' i) v))) =
      cellShift (thread b v) * P := by
  refine towing h _ _ _ _ _ _ rfl ?_
  apply arr_ext; intro j
  rw [castCord_apply,onCord_apply,onCord_apply,castCord_apply]
  exact motor_hike i hp ..

lemma steer_inv (P : HPerm (Cell E)) : steer P⁻¹ = (steer P)⁻¹ := by standardize; rfl

end OAI.NumberTheory.RankCircuits.Crystal.Deck

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) {s : Slot} (l : Low s)

open Crystal.Deck
variable [PlaceAPI]
variable {a b : Duet} (h : Adjacent a b)
include l
lemma sticker_tractor (f θ θ') :
    z.Sticker ((z.thrust s b (dst f) θ')⁻¹ * (z.pulley s h f * z.thrust s a (src f) θ))
      (fun i => steer (tractor h s.a f θ θ' i)) := by
  convert (z.sticker_thrust l b (dst f) θ').inv.mul
    ((z.sticker_pulley l h f).mul (z.sticker_thrust l a (src f) θ)) using 1
  funext i; rw [tractor,steer_mul,steer_inv,steer_mul]; rfl

end OAI.NumberTheory.RankCircuits.Archive
