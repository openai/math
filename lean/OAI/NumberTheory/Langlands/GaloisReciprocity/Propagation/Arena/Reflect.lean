module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Arena.Axis
import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.SplitGate
import OAI.NumberTheory.Langlands.MixedCut
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner.Fold
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.MixOps
import OAI.NumberTheory.Langlands.LayoutScore
import OAI.NumberTheory.Langlands.SplitBasic
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-! # High reflections from Gate technology -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Real WeightMonodromy.LT.Corner
open scoped Ac

namespace Arena
variable {p : Scale} (a : Arena p)

section
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] {Z : D}
variable {I : Type} (S : Split Z I) (s : Set I)
variable {b : ℝ} {x y : Flag Z} (g : IsoA Z Z)

theorem iso_cut (hx : Band b x) (t) :
    (send b g.hom.asRel x).ge t = g.sub (x.ge t) := by
  rw [send, RelA.ge_pushScore]
  split
  · rw [Score.InRange.ge_eq_top hx ‹_›, map_top]
  split
  · rfl
  · rw [Score.InRange.ge_eq_bot hx (lt_of_not_ge ‹_›), map_bot]

theorem iso_crop (hg : g.hom.Blockwise S S) (hx : Band b x) (hy : Band b y) :
    dist (crop S s (send b g.hom.asRel x)) (crop S s (send b g.hom.asRel y)) =
    dist (crop S s x) (crop S s y) := by
  have rk' (A) : rk (g.sub A) = rk A := (len D).sb_push_monic g.hom_monic A
  have fixed : g.sub (S.part s) = S.part s :=
    eq_of_le_of_rk_ge (Mor.sends_iff_push.mp (hg.part s)) (rk' _).ge
  apply same
  intro l r
  simp only [crop, Sb.ge_subScore, ← Mor.pull_inf, Sb.rk_pull_incl, iso_cut g hx, iso_cut g hy]
  nth_rw 1 [← fixed]
  rw [← map_inf, ← map_inf, rk']
where
  same {W : D} {x y u v : Flag W}
      (h : ∀ l r, rk (x.ge l ⊓ y.ge r) = rk (u.ge l ⊓ v.ge r)) :

      dist x y = dist u v := by
    have law : x.pairLaw y = u.pairLaw v := by
      apply Score.pairLaw_unique
      refine ⟨inferInstance, fun l r => ?_⟩
      rw [Score.pairLaw_real_Ici_prod_Ici, h]
    change x.d2 y = u.d2 v
    rw [Score.d2, law]
    rfl

theorem iso_zero (hb : 0 ≤ b) : send b g.hom.asRel 0 = 0 := by
  ext t : 2
  rw [iso_cut g (.zero hb)]
  change g.sub ((Score.constant 0).ge t) = (Score.constant 0).ge t
  rw [Score.ge_constant]
  split
  · rw [map_top]
  · rw [map_bot]

end

variable (i j : Fin p.N)

def star (t : (a.pkt.high i).idx) := a.w.star ((a.pkt.high i).label t)
def rootRel := a.P.turnRel (a.pkt.high i).lay (a.star i)
def turn (x) := send p.b (a.rootRel i) x
def gate : IsoA (a.edge j i).obj (a.edge j i).obj := a.P.splitGate (a.pkt.edge j i).split (a.star i ∘ Prod.snd)
def transport (u : a.Leaf j i) : a.Leaf j i := send p.b (a.gate i j).hom.asRel u

theorem move_mix [Panel.EvalAPI] {Z : a.C} {I : Type} [Finite I] (S : Split Z I) (f g) :
    send p.b (a.P.splitGate S g).hom.asRel (shade p.b (a.P.mix S f)) =
    shade p.b (a.P.mix S (fun i => (f i).comap (g i))) := by
  unfold shade
  rw [send_seq]
  ext t : 2
  rw [send, send, RelA.ge_pushScore, RelA.ge_pushScore]
  split
  · rfl
  split
  · rw [mix_ge, mix_ge, RelA.refl_seq, RelA.refl_push, RelA.asRel_push]
    exact a.P.mixedCut_splitGate S f g t
  · rfl

theorem red_eq [Panel.EvalAPI] :
    a.transport i j (a.lowInk j i) = a.red j i :=
  a.move_mix (a.pkt.edge j i).split (a.inputs j ∘ Prod.fst) (a.star i ∘ Prod.snd)

theorem flip : (a.rootRel i).flip = a.rootRel i := by
  have inv : (a.star i)⁻¹ = a.star i := by
    apply inv_eq_of_mul_eq_one_left
    exact funext fun _ => a.ready.inv _
  rw [rootRel, Panel.turnRel, RelA.flip_seq, RelA.flip_seq, RelA.flip_flip,
    RelA.flip_asRel, ← Panel.splitGate_inv, inv, RelA.seq_assoc]

theorem error : 2*p.err ≤ p.η ^ 2 := by tropical [p.large]

theorem root_fine : Fine p.b p.η (a.rootRel i) :=
  ⟨p.bp.le, p.ηp.le, (a.P.turnRel_defect ..).trans
    ((mul_le_mul_of_nonneg_left (a.pkt.high_ok i) (by norm_num)).trans error)⟩

def alt (x : a.F) : a.F :=
  send p.b (a.edge j i).pack (a.transport i j (send p.b (a.edge j i).pack.flip x))

theorem compare (x) : dist (a.alt i j x) (a.turn i x) ≤ 4*p.b*p.η := by
  rw [alt, transport, send_seq, send_seq]
  apply send_change p.bp.le p.ηp.le
  exact (a.P.turnRel_refines (a.pkt.right j i) (a.star i)).trans error

theorem block :
    (a.gate i j).hom.Blockwise (a.edge j i).split (a.edge j i).split :=
  a.P.splitGate_blockwise _ _

theorem follow {u} (hu : Band p.b u) {x e}
    (h : dist (send p.b (a.edge j i).pack u) x ≤ e) :
    dist (send p.b (a.edge j i).pack (a.transport i j u)) (a.turn i x) ≤ e + p.e 800 := by
  have pre : dist u (send p.b (a.edge j i).pack.flip x) ≤ 4*p.b*p.δ + e :=
    (dist_triangle ..).trans (add_le_add
      ((dist_comm ..).le.trans ((a.edge_ok j i).fine.back hu))
      ((send_dist ..).trans h))
  apply (dist_triangle _ (a.alt i j x) _).trans
  refine (add_le_add ((send_dist ..).trans ((send_dist ..).trans pre)) (a.compare ..)).trans ?_
  rw [add_comm _ e, add_assoc]
  exact add_le_add le_rfl (by tropical [p.large])

theorem price (x) :
    cost p.b (a.lo j) (a.turn i x) ≤ cost p.b (a.lo j) x + p.e 600 := by
  let L := (a.edge j i).map Prod.fst
  have al : L.Aligns (len a.D) (a.lo j) (p.δ ^ 2) := a.left j i
  obtain ⟨u, h⟩ := get p.bp.le L x (p.pos_e 800)
  have h' : Matches p.b L (a.turn i x) (a.transport i j u) ((cost p.b L x + p.e 800) + p.e 800) :=
    ⟨send_band p.bp.le _ _, stable_send ((a.block i j).map Prod.fst).asRel h.stable,
      a.follow i j h.band h.fee⟩

  have : 8*p.b*p.δ + 2*p.e 800 ≤ p.e 600 := by tropical [p.large]
  linear_combination cost_align (x := a.turn i x) p.bp.le p.δnn al + h'.bound +
    cost_align (x := x) p.bp.le p.δnn al.symm + this

public theorem reflection [Panel.EvalAPI] : Nonempty (a.Axis i) := by
  have small : 4*p.b*p.η ≤ p.e 800 := by tropical [p.large]
  exact ⟨{
    turn := a.turn i
    edgeMap := a.transport i
    band := send_band p.bp.le _
    contract := send_dist _ _
    origin := (a.root_fine i).zero.trans small
    twice := by
      intro x hx
      have h := (a.root_fine i).back hx
      rw [a.flip] at h
      exact h.trans small
    fee := a.price i
    rep := fun {j _ _ _} h =>
      ⟨send_band p.bp.le _ _, stable_send (a.block i j).asRel h.stable,
        a.follow i j h.band h.fee⟩
    red := fun j => a.red_eq i j
    zero := fun j => iso_zero (a.gate i j) p.bp.le
    iso := iso_crop _ _ _ (a.block i i)
  }⟩

end Arena

