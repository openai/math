module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Panorama
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageLens
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkRange
public import OAI.NumberTheory.Langlands.SageTight

/-!
# Full incidence package

Read the special pushforward on the **actual exchange model**
(defining the energy etc.); full incidence; layer lens; marked readout.
At all adequate levels. The levels make it possible to prove statements
at the necessary precisions, not just specify a procedure "in the limit".
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Filter Shape.Rattle

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
  {B : Ordnance r.dst} {f : r.Flame A} {l l' m : ℕ}

def Flame.Ship (f : r.Flame A) : Prop :=
  ∀ z, (f.stamp z).Vertical f.M.param

def Flame.Speed (f : r.Flame A) : Prop :=
  ∃ (s : Finset r.Hot) (L : ELine f.M.gd),
    L.cls = (∑ z ∈ s, (f.stamp z).L.cls) ∧ RelAmple f.M.map L.val

lemma Flame.Ok.ship [Subsingleton r.Hot] (h : f.Ok) : f.Ship := by
  intro z
  obtain ⟨d, hd⟩ := h.unary z z.solo
  rw [← hd]
  exact d.vertical

lemma Flame.Ok.ship_unary [Subsingleton R.I] (h : f.Ok) : f.Ship := by
  have : Subsingleton r.Hot := ⟨fun _ _ => Hot.ext (Subsingleton.elim ..)⟩
  exact h.ship

lemma Hot.markers (z : r.Hot) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      MarkRange z.outWord a t m ∧ MarkRange z.inWord a t m := by
  filter_upwards [eventually_ge_atTop (MarkRange.threshold z.outWord a),
    eventually_ge_atTop (MarkRange.threshold z.inWord a)] with t x y
  filter_upwards [eventually_ge_atTop (MarkRange.level a t)] with m hm
  exact ⟨MarkRange.level_iff.mpr ⟨x, Nat.cast_le.mpr hm⟩,
    MarkRange.level_iff.mpr ⟨y, Nat.cast_le.mpr hm⟩⟩

private lemma fits (S : Shape R) (h : 0 < m) :
    ∀ᶠ l : ℕ in atTop, S.Fits m l :=
  (eventually_ge_atTop (m + S.buffer)).mono (fun _ e =>
    ⟨Nat.cast_pos.mpr h, by change (m : ℕ∞) + S.buffer ≤ _; exact_mod_cast e⟩)

lemma Flame.Ok.fair_fits (h : f.Ok) (g : r.Match A B) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ l' : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
      S.Fits m l ∧ r.dst.Fits m l' ∧ ∃ p : r.Roll A f.M B l l', p.Fair f := by
  filter_upwards [eventually_gt_atTop 0] with m hm
  filter_upwards [fits r.dst hm, eventually_gt_atTop 0] with l' hd hl
  filter_upwards [fits S hm, h.rolls g l' hl] with l s e
  exact ⟨s, hd, e⟩

variable
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [Crossing R.p R.k R.n R.E]

structure Roll.Flash [NeZero l] (f : r.Flame A)
    (p : r.Roll A f.M B l l') (k : S.Fits m l) (k' : r.dst.Fits m l') : Prop where
  wave : p.Wave f.stamp k k'
  tight (w : p.Wake f.stamp k k') : f.Speed → IntegralMap w.map
  lens (w : p.Wake f.stamp k k') : Roll.Lens w
  panorama (w : p.Wake f.stamp k k') (z : r.Hot) :
    z.Panorama k (push w.map p.spool.foam)

end Shape.Rattle

class FlashAPI (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [Crossing R.p R.k R.n R.E] : Prop where
  flash {S : Shape R} {r : S.Rattle} {A : Ordnance S}
      {B : Ordnance r.dst} {f : r.Flame A} {l l' m : ℕ} [NeZero l] {p : r.Roll A f.M B l l'} :
    p.Fair f → f.Ship → ∀ (k : S.Fits m l) (k' : r.dst.Fits m l'), p.Flash f k k'

alias Shape.Rattle.Roll.Fair.flash := FlashAPI.flash

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [Crossing R.p R.k R.n R.E]

theorem FlashAPI.make [WaveAPI R] [LensAPI R] [PanoramaAPI R]
    [AmpleAPI] [ChartedAPI R.k] : FlashAPI R where
  flash hp h k k' := by
    have g := hp.toLit.wave h k k'
    exact {
      wave := g
      lens := g.lens hp.toLit
      panorama w z := g.panorama w z (h z)
      tight w speed := by
        obtain ⟨s, L, e, amp⟩ := speed
        exact w.tight_joint g.reeds g.reflux s L e amp }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
