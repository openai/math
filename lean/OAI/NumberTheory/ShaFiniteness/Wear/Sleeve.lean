module
public import OAI.NumberTheory.ShaFiniteness.Wear.Deck
public import OAI.NumberTheory.ShaFiniteness.Wear.Paint

/-!
# Sleeves for a shadow
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Shield Pas Classical
variable (u : Play) (g : Gauge u.d)

def palButton (b : Button) : IPred u.d.S :=
  ★[k := g.index](fun x => b (k x) = true)

set_option backward.isDefEq.respectTransparency false in
theorem palMask (b) :
    u.z.front (zMask (select (u.palIndex g) b)) =
      u.send (Op.mask (u.palButton g b)) := by
  rw [u.send_mask]
  unfold palButton Gauge.index palIndex pal
  standardize
  simp [Matrix.diagonal_map,Port.sub,Port.snd]
  congr!

variable (s : Stamp) (p : Nat.Primes)

theorem deckMask (b) :
    (u.deck g s p).mask b = u.tint s p (u.d.lift (Op.mask (u.palButton g b))) := by
  change u.z.verY (lip s) (std p) .sep .sep (u.z.front (zMask (select (u.palIndex g) b))) = _
  rw [u.palMask, tint, u.playY_lift]

theorem deckIndex (i) : (u.deck g s p).index i = g.index (isnd i) := by
  change u.palIndex g i = _
  unfold palIndex pal Gauge.index
  standardize; rfl

theorem button_lane (b) (x : u.d.S) :
    ★[q := u.palButton g b](q x) →
      ∃ i, select (u.deck g s p).index b i = std true ∧ isnd i = x := by
  change _ → ∃ i, select (u.palIndex g) b i = std true ∧ isnd i = x
  have h := u.h.ne
  unfold palButton Gauge.index palIndex pal
  standardize with h
  exact fun e => ⟨(Classical.choice h,x),e,rfl⟩

variable {s} {ι : Type}

def shoulder (A : Layer u.d s ι) : Line u.z.L :=
  ★[d := A.level](fun i => d i.2)

theorem shoulder_apply (A : Layer u.d s ι) (i) : u.shoulder A i = A.level (isnd i) := by
  unfold shoulder; standardize; rfl

variable [Fintype ι]

theorem sleeve (lo hi : Layer u.d s ι) (k : Slides g lo hi) :
    (u.deck g s p).Sleeve (u.shoulder lo) (u.shoulder hi)
      (u.paint s p (u.shadow lo)) (u.paint s p (u.shadow hi)) where
  slope i j := by
    rw [u.deckIndex, u.deckIndex, shoulder_apply, shoulder_apply]
    exact k _ _
  bound i := by rw [shoulder_apply]; exact lo.bound _
  high b a h := by
    rw [u.deckMask]
    apply le_trans _ (u.paint_tail s p a)
    apply u.paint_shade
    apply u.shade_dark
    intro x hx
    obtain ⟨i,e,rfl⟩ := u.button_lane g s p b x hx
    rw [←u.shoulder_apply]
    exact h i e
  low b a h := by
    refine ⟨_,u.paint_tail s p a,u.paint_free s p a,?_⟩
    rw [u.deckMask]
    apply u.paint_shade
    apply u.shade_light
    intro x hx
    obtain ⟨i,e,rfl⟩ := u.button_lane g s p b x hx
    rw [←u.shoulder_apply]
    exact h i e

end OAI.NumberTheory.ShaFiniteness.Init.Play
