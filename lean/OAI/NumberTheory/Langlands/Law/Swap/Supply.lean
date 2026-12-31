module

public import OAI.NumberTheory.Langlands.Law.Swap.Overlap
import OAI.NumberTheory.Langlands.Law.Swap.Syntax
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Proto-exchange rows with sparse projections and kernels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Port

structure Plan where
  gap : ℝ
  pos : 0 < gap
  base : Bool → ℝ
  nonneg : ∀ s, 0 ≤ base s
  bound : ∀ s, base s + gap ≤ 1

def Plan.total (P : Plan) := P.gap + ∑ s, P.base s

variable {A : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  {X Y : A} {ι : Type} {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)}
local notation "ν" => Length.sb (len A)

structure Rows (op : ∀ s, ι → Mor (H s) (H s)) (p : ∀ s, Port (double H s) X)
    {n : ℕ} (F : Fin n → Twin X) (P : Plan) (r : ℝ) : Prop where
  mass (i) : ν (F i) = P.total * len A X
  quiet (i) : Quiet op p (F i) r
  kernel (s) : Sparse (fun i => single (F i) s) (P.base s) r
  proj (s) : Sparse (fun i => project (F i) s) (P.base s + P.gap) r

def Twin.inflate (J : Twin X) (v : Port X Y) : Twin Y := (v.array Bool).sub J

theorem Quiet.inflate {p : ∀ s, Port (double H s) X} {J : Twin X} {r}
    (h : Quiet op p J r) (v : Port X Y)
    {d : ℝ} (dp : 0 ≤ d) (scale : len A Y = d * len A X) :
    Quiet op (fun s => (p s).trans v) (J.inflate v) (d*r) := by
  intro g
  simp only [Twin.inflate, slotMap, defect, insert_trans]
  rw [← rect_map, ← array_push, ← Port.sub_sup, sb_array _ scale, sb_array _ scale,
    ← mul_sub]
  exact mul_le_mul_of_nonneg_left (h g) dp

omit [Tensor A] [TensorMeasured A] in
private theorem fractions (J : Twin X) (h : 0 < gap J) (xp : 0 < len A X) :
    ∃ P : Plan, gap J = P.gap * len A X ∧ ν J = P.total * len A X ∧
      (∀ s, ν (single J s) = P.base s * len A X) ∧
      (∀ s, ν (project J s) = (P.base s + P.gap) * len A X) := by
  let P : Plan := {
    gap := gap J / len A X
    pos := div_pos h xp
    base s := ν (single J s) / len A X
    nonneg _ := div_nonneg (Length.sb_nonneg ..) xp.le
    bound s := by
      rw [gap_eq J s, ← add_div, add_sub_cancel, div_le_one xp]
      exact Length.sb_le ..
  }
  refine ⟨P,?_,?_,?_,?_⟩ <;>
    simp only [Plan.total,P,Fintype.sum_bool,add_mul,div_mul_cancel₀ _ xp.ne', implies_true]
  · rw [gap_eq J true]
    nth_rw 1 [← mass_project J true]
    simp; ring
  · intro s; rw [gap_eq J s]; ring

namespace Kit
variable (K : Kit op) {T R : Word} {n : ℕ}

section

variable (p : Posts T) (J : Twin (K.obj T)) (t : Stage n T R) (i : Fin n)

private def row : Twin (K.obj R) :=
  (J.inflate (K.seat (t.f i))).move (fun s => (t.σ p i s).drive K)

private theorem leg (s) :
    single (K.row p J t i) s = (K.seat (t.placed p s i)).sub (single J s) := by
  rw [row,Twin.single_move,single,Twin.inflate,pull_incl_array,
    ← sub_ofIso, ← sub_trans, seat, Shuttle.drive, Ctx.Emb.port_action]
  rfl

private theorem proj (s) :
    project (K.row p J t i) s = (K.seat (t.placed p s i)).sub (project J s) := by
  rw [row,Twin.project_move,project,Twin.inflate,push_proj_array,
    ← sub_ofIso, ← sub_trans, seat, Shuttle.drive, Ctx.Emb.port_action]
  rfl

private theorem cost {r d} (h : Quiet op (K.chairs p) J r)
    (dp : 0 ≤ d) (scale : len A (K.obj R) = d * len A (K.obj T)) :
    Quiet op (K.chairs t.home) (K.row p J t i) (d*r) := by
  have e : K.chairs t.home = fun s =>
      ((K.chairs p s).trans (K.seat (t.f i))).trans (ofIso ((t.σ p i s).drive K)) := by
    funext s
    unfold chairs seat
    rw [← Ctx.Emb.port_trans]
    exact ((t.σ p i s).drive_port K).symm
  rw [e]
  exact (h.inflate _ dp scale).along _


private theorem ok [QLinear A] (h : K.Can J) : K.Can (K.row p J t i) := by
  intro S k
  refine S.push _ ?_ (h.inflate _ S k)
  intro a b
  rw [bipro.iso_hom]
  by_cases e : a = b
  · rw [e,bipro.entry_map]
    exact Shuttle.writes _ _ k
  rw [bipro.entry_map_ne _ e]
  exact S.zero

end

variable [QLinear A]

theorem supply {δ} (h : K.Proto δ) :
    ∃ P : Plan, ∀ n, 0 < n →
      ∃ R : Word, UsesSeed R ∧ 0 < len A (K.obj R) ∧
        ∃ (p : Posts R) (F : Fin n → Twin (K.obj R)),
          (∀ i, K.Can (F i)) ∧ Rows op (K.chairs p) F P (δ * P.gap * len A (K.obj R)) := by
  obtain ⟨T,⟨seed⟩,tp,p,J,can,g⟩ := h
  obtain ⟨P,eg,em,single_mu,proj_mu⟩ := fractions J g.gap_pos tp
  refine ⟨P, fun n np => ?_⟩
  obtain ⟨R,rp,⟨t⟩⟩ := Stage.make p K tp n
  let i₀ : Fin n := ⟨0,np⟩
  obtain ⟨d,scale⟩ := (K.seat (t.f i₀)).len_multiple
  have dp := pos_of_mul_pos_left (scale ▸ rp) tp.le
  refine ⟨R,⟨seed.trans (t.f i₀)⟩,rp,t.home,K.row p J t,
    fun i => K.ok _ _ _ _ can, ?_⟩
  rw [show δ * P.gap * len A (K.obj R) = d * (δ * gap J) from by rw [eg,scale]; ring]
  constructor
  · intro i
    rw [row,Twin.mass_move,Twin.inflate,sb_array _ scale,em,scale]
    ring
  · exact fun i => K.cost p J t i g.quiet dp.le scale
  · intro s
    simp only [leg]
    exact (g.ker s).sparse K.label (p s) scale rp (single_mu s) (t.shares p s)
  · intro s
    simp only [proj]
    exact (g.proj s).sparse K.label (p s) scale rp (proj_mu s) (t.shares p s)

end Kit
end OAI.NumberTheory.Langlands.Law.Swap
