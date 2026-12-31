module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Clay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ParlorBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.MarketLip

/-!
# The outer-limit window
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology Glaze
open Matrix

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

namespace Terrace
variable (P : Terrace Q g V)
variable {m n : Machine L.P} {w v : Ctx Noise} {E F : Clear U R}

def see (w : Ctx Noise) (E) (b : Book g w.pos m) (T) :=
  (P.emblazon w E).paint fun j => ((P.S j).pack w E).read b T

def seeSlots (w : Ctx Noise) (b : Book g w.pos m) (T) :=
  (P.clay w).paint fun j => ((P.S j).slotPack w).read b T

lemma clear_see (b : Book g w.pos m) (T) : P.rack.IsClear (P.see w E b T) :=
  (P.clear_iff _).mpr ⟨_,rfl⟩

variable [U.CI] [SurfaceTheorem]

@[instance_reducible]
def window (w : Ctx Noise) (E) :
    WindowPane g w.pos (coins L w ⊗ₒ E) (Sb (P.rack.rawRoom w E)) where
  view := P.see w E
  extend {_ _ _ b' _} h T :=
    Tray.congr _ ((P.sees b').mono fun _ hj => Pack.read_extend _ hj h T)
  rk_view b _ h := tendsto_nhds_unique (Tray.tendsto_paint _ _)
    (tendsto_const_nhds.congr' ((P.sees b).mono fun _ hj => (Pack.rk_read _ hj h).symm))
  full b :=
    (Tray.congr _ ((P.sees b).mono fun _ hj => Pack.read_full _ hj)).trans (Tray.top _)
  bot b :=
    (Tray.congr _ ((P.sees b).mono fun _ hj => Pack.read_bot _ hj)).trans (Tray.bot _)
  inf b T U :=
    (Tray.congr _ ((P.sees b).mono fun _ hj => Pack.read_inf _ hj T U)).trans (Tray.inf ..)
  sup b _ _ h k :=
    (Tray.congr _ ((P.sees b).mono fun _ hj => Pack.read_sup _ hj h k)).trans (Tray.sup ..)

open scoped Analysis.Langlands.Frobenius ModeAlg.BlockNorm

variable [PriceTheorem] [OnClock D] [NozzleAPI] [ChargeTensorAPI]

private lemma cont_price (Q : Vault D L) (b : Book g w.pos m) (t : ℝ)
    (K : CutTilt (Rule m E)) (h : K.Uses L.Formula) :
    Continuous (fun x => Q.voice.price b.X (b.aim * M.col x) t K) := by
  have c : Continuous (M.col (ι := w.pos)) :=
    continuous_matrix fun i _ => continuous_apply i
  exact (Q.audible.price_cont K h (s := {b.X}) isCompact_singleton
    (by simpa using b.legal)).comp_continuous
    (continuous_const.prodMk ((continuous_const.matrix_mul c).prodMk continuous_const))
    (fun _ => Set.mem_singleton _)

variable [T2Space G] [CompactSpace G]

lemma licensed {x} {φ : P.Grade w E} (hφ : P.Fired x φ) :
    (P.window w E).Licensed Q.voice x φ where
  top := (P.fired_settled hφ).1
  nonpos := (P.fired_settled hφ).2
  price b t K h := by
    obtain ⟨d,hd,hs⟩ := hφ
    obtain ⟨y,hy,hr⟩ := row_reads Q.continuous hd
    refine tendsto_nhds_unique
      (P.tendsto_score hd hs K (fun T j => ((P.S j).pack w E).read b T) t)
      ((((cont_price Q b t K h).tendsto x).comp hy).congr' ?_)
    filter_upwards [P.air b,hr] with j hb hj
    obtain ⟨r,hl,hc,_⟩ := (P.S j).launch true (d := Dial.row j ∘ d) hj E
    have k := hl.price (hb.trans (Session.Twin.open_subset ..)) K h t
    rw [hc] at k
    exact k.symm

@[instance_reducible]
def room (w : Ctx Noise) (E) :
    Parlor g Q.voice w.pos (coins L w ⊗ₒ E) (Sb (P.rack.rawRoom w E)) where
  toWindowPane := P.window w E
  total x := by
    obtain ⟨_,h⟩ := P.exists_fired w E x
    exact ⟨_,P.licensed h⟩

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
