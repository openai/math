module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Plank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Pilot
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Regatta
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Vessel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Meter
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Jitter
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tint
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Shop
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature

/-!
# Deep dive

Both offerings lead to inexpensive readings:

* Wet: hide temperature negative; costs affordable.
* Bright: buy a positive reading, ignoring jitter in digit
  extraction, which is negligible.

Thus we get the full deck.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open ArithmeticGeometry.Langlands.Pack Logic.Langlands.Pulse Real

section
variable {M : Mission} [Scope] [Clock]

namespace Race

open Analysis.Langlands

variable {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ}
    {L : ∀ [Tick], Stage M} {n : ∀ [Tick], ℕ}
    [∀ [Tick], NeZero a.radix] [∀ [Tick], NeZero n]
    {b : ∀ [Tick], Band} {K : ℕ} {q S : ∀ [Tick], Alphabet}
    (r : Race T a L n)
include r

lemma hide (h : Often (Wet L a n K q)) (u : ∀ [Tick], Port q S)
    (hb : Docked (2*T) b) :
    Handy ((vessel L (Port.left (Base a M.r n) S)).hide b) := by
  let x : ∀ [Tick], L.pane .low b → Port (words a) (Base a M.r n) :=
    fun i => Stage.hide _ n (L.dir .low b M.d i) a.shift
  have mid : Handy (L.tint (fun i => (x i).trans (.left _ q)) (-temp a)) := by
    apply handy_of_synth (K:=K) (r:=x) r.world hb.toWindow heat _
      r.drum_log r.count_pos up r.toll r.count_charge
    · pulse [h,r.fits hb,sqrt_cap_range r.pay] with g f R
      exact g _ f _ R
    · simpa only [neg_sq] using hides_price r.valid
  exact tinted r.world mid (.left _ S) (fun [_] =>
    ⟨_, (Port.apart _ _).pre_right u⟩)

variable [EN.ReadingComparisonResults]

lemma ask (h : Often (Bright L a n K q)) (u : ∀ [Tick], Port q S)
    (hb : Docked (2*T) b)
    {θ : ∀ [Tick], Fin a.digits → ℝ} (hp : Often (a.permits θ)) :
    Cheap ((vessel L (Port.left (Base a M.r n) S)).deck.y b θ) := by
  let x : ∀ [Tick], L.pane .high b → Port _ _ :=
    fun i => Stage.bare n a.radix (L.dir .high b M.d i) θ
  have mid : Handy (L.tint (fun i => (x i).trans (.left _ q)) (temp a)) := by
    have b₁ := ask_price r.valid
    have sz : Moderate base (glim (temp a^2 * log (Nat.card (torus a.digits a.radix)))) := by
      convert b₁ using 1
      pulse; rw [Nat.card_congr (rowIso a)]
    apply handy_of_synth (K:=K) (r:=x) r.world hb.toWindow heat sz
      r.radix_log (by pulse [r.valid]; exact Pad.Valid.digits) up _ r.digit_charge
    · pulse [h,hp,r.fits hb,sqrt_cap_range r.pay] with g p f R
      exact g _ p _ f _ R
    · convert b₁ using 1
      pulse; rw [Veil.row_log]; rfl
  refine (tinted r.world mid (socket S) (socket_room S u)).cheap.congr ?_
  refine Hazy.paint _ (works_slot r.world.works) ?_
  intro i
  refine hazy_gap2.mpr (le_antisymm ((ink_le ?_).trans r.jitter.le) (gap2_nonneg ..))
  pulse [r.world.climate] with c
  exact Dive.jitter S (L.dir .high b M.d i) θ c

end Race

end

public theorem descend {M : Mission} [Anchor] [Sweep.Helm] [EN.ReadingComparisonResults] :
    DiveDecks M := by
  intro _ _ T a _ L n _ K l c _ f
  let r : Race T a L n := ⟨l,c,K,f⟩
  obtain ⟨_,q,w⟩ := r.wet
  obtain ⟨_,q',w'⟩ := r.bright
  have s := l.steers (.left _ (q.prod q')) (fun hb => r.hide w (.left ..) hb)
    (by intro b hb θ hp; exact r.ask w' (.right ..) hb hp)
  refine ⟨_,(Port.left _ (q.prod q')).trans (.left ..),(Sweep.Helm.pilot s).1,fun _ => ?_⟩
  pulse [l.world.works,l.world.climate] with g h
  exact seat L _ g h _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
