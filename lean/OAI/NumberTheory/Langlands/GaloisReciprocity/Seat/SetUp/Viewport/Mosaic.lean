module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.Tint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Shutters
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Product

/-!
# Mosaic of a viewport

Decompose a zoned visor into shards by finitely many shutters.
The mosaic screen is a product of all shard screens. Its cuts
can be read in arithmetic by fusing physical cuts in individual
shards.

The whole viewport screen has a beam into the mosaic. Not invertible:
a cut need not decompose by shards. But zoned cuts do.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.Viewport

open ArithmeticIntersections Arith OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {M : MountOp S R}
variable {p : Nat.Primes} {w a b : ℝ} {T : k.SetUp M w p a b} {A B : Alphabet}
variable {F : Profile K.G} {V : Visor T.win} {ι : Type} [Fintype ι] {L : ι → k.Mask p}
variable [SpCylAPI] (P : T.Viewport F V) (σ : k.Shutters p F L)

abbrev panel (i : ι) : Screen S :=
  (P.shard (σ.orbital i)).screen

def wt (i : ι) : ℝ :=
  T.size (P.shard (σ.orbital i)) / T.size V

structure Mosaic where
  size : 0 < T.size V
  screen : Screen S
  atPanel (i) : Beam screen (P.panel σ i)
  split : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Split screen (P.panel σ) atPanel (P.wt σ)

theorem sum_size :
    (∑ i, T.size (P.shard (σ.orbital i))) = T.size V := by
  simp_rw [SetUp.size, P.frame_shard]
  exact P.rk_clips σ (P.frame _)

theorem sum_wt (hv : 0 < T.size V) :
    (∑ i, P.wt σ i * (P.panel σ i).rank) = 1 := by
  unfold wt panel
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hv.ne']
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (P.sum_size σ)
  rw [← Rack.rk_top _ finiteKit.unit, ← T.rk_glass, T.glass_top, T.rk_frame]

theorem mosaic (hv : 0 < T.size V) : Nonempty (P.Mosaic σ) := by
  obtain ⟨X, q, h⟩ := Split.exists_product (P.panel σ) (P.wt σ)
    (fun _ => div_nonneg (T.size_nonneg _) hv.le)
    (fun _ e => div_pos ((T.size_pos _).mp e) hv) (.inr (P.sum_wt σ hv))
  exact ⟨⟨hv, X, q, h⟩⟩

namespace Mosaic

variable {P σ} (m : P.Mosaic σ)

@[simp] theorem rank : m.screen.rank = 1 :=
  m.split.rank_eq.trans (P.sum_wt σ m.size)

def piece (i : ι) (x : m.screen.Cut A) : k.Acut (M.r.tile A) w p a b :=
  T.glass (P.shard (σ.orbital i)) ((m.atPanel i).cut x)

def send (x : m.screen.Cut A) : k.Acut (M.r.tile A) w p a b :=
  Finset.univ.sup fun i => m.piece i x

theorem piece_pane (i : ι) (x : m.screen.Cut A) :
    m.piece i x ≤ k.pane (M.r.tile A) w p a b F (L i) :=
  (T.in_frame ..).trans (P.shard_pane _ _)

theorem perp (x : m.screen.Cut A) (i) :
    m.send x ⊓ k.pane (M.r.tile A) w p a b F (L i) = m.piece i x :=
  P.clip_piece σ (fun j => m.piece_pane j x) i

theorem inj : Function.Injective (m.send (A := A)) :=
  fun _ _ h => m.split.inj fun i =>
    T.glass_injective _ ((m.perp _ i).symm.trans (h ▸ m.perp _ i))

@[simp] theorem send_bot : m.send (⊥ : m.screen.Cut A) = ⊥ := by
  simp [send, piece]

@[simp] theorem send_top : m.send (⊤ : m.screen.Cut A) = T.frame V A := by
  simp only [send, piece, Beam.cut_top, T.glass_top, P.frame_shard]
  exact P.clip_all σ (P.frame A)

@[simp] theorem send_inf (x y : m.screen.Cut A) :
    m.send (x ⊓ y) = m.send x ⊓ m.send y := by
  unfold send
  rw [P.inf_pieces σ (m.piece_pane · x) (m.piece_pane · y)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [piece, (m.split.exact i).inf, T.glass_inf]
  rfl

@[simp] theorem send_sup (x y : m.screen.Cut A) :
    m.send (x ⊔ y) = m.send x ⊔ m.send y := by
  unfold send
  rw [← Finset.sup_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [piece, (m.split.exact i).sup, T.glass_sup]
  rfl

theorem rk_send (x : m.screen.Cut A) : rk (m.send x) = T.size V * rk x := by
  rw [send, P.rk_pieces σ (m.piece_pane · x), m.split.rk_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece, T.rk_glass, wt, ← mul_assoc, mul_div_cancel₀ _ m.size.ne']

theorem piece_push (f : Port A B) (x : m.screen.Cut A) (i) :
    m.piece i (m.screen.push f x) =
      toDual (M.r.weaveWin (k.t.T w) _ _ _ f (m.piece i x).ofDual) := by
  rw [piece, Beam.cut_push]
  exact T.glass_push ..

theorem send_push (f : Port A B) (x : m.screen.Cut A) :
    m.send (m.screen.push f x) =
      toDual (M.r.weaveWin (k.t.T w) _ _ _ f (m.send x).ofDual) := by
  unfold send
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sup_empty, ofDual_bot, M.r.weaveWin_top, toDual_top]
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ofDual_sup, M.r.weaveWin_inf, toDual_inf,
      ih, m.piece_push]

/-- Beam into mosaic via cropping by shards. -/
def splice : Beam V.screen m.screen :=
  m.split.lift fun i => Visor.res (P.shard_le (σ.orbital i))

@[simp] theorem project_splice (i) (x : V.screen.Cut A) :
    (m.atPanel i).cut (m.splice.cut x) = (Visor.res (P.shard_le (σ.orbital i))).cut x :=
  m.split.cut_lift ..

theorem piece_splice (i) (x : V.screen.Cut A) :
    m.piece i (m.splice.cut x) =
      T.glass V x ⊓ k.pane (M.r.tile A) w p a b F (L i) := by
  rw [piece, project_splice, P.glass_shard]

theorem send_splice {x : V.screen.Cut A}
    (hx : k.Zoned (M.r.tile A) w p a b F (T.glass V x)) :
    m.send (m.splice.cut x) = T.glass V x := by
  simp only [send, m.piece_splice]
  exact P.clip_all σ hx

theorem rk_splice {x : V.screen.Cut A}
    (hx : k.Zoned (M.r.tile A) w p a b F (T.glass V x)) :
    rk (m.splice.cut x) = rk x :=
  mul_left_cancel₀ m.size.ne' (by rw [← m.rk_send, m.send_splice hx, T.rk_glass])

theorem exact_splice {X : Screen S} {f : Beam X V.screen} (hf : f.Exact)
    (hz : ∀ {A} (x : X.Cut A), k.Zoned (M.r.tile A) w p a b F (T.glass V (f.cut x))) :
    (m.splice.comp f).Exact := by
  intro A
  constructor
  · intro x y
    apply m.inj
    simp only [Beam.lip_apply, Beam.cut_comp, m.send_inf, m.send_splice (hz _)]
    rw [hf.inf, T.glass_inf]
  · intro x y
    apply m.inj
    simp only [Beam.lip_apply, Beam.cut_comp, m.send_sup, m.send_splice (hz _)]
    rw [hf.sup, T.glass_sup]

end Mosaic
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.Viewport
