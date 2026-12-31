module

public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Docking the through system at a passive model

ABI seam for actual low window/through instances. A dock relates a through
cloud to a local (scalar) model on the **same** wires. At every width, a
link embeds passive cuts in active cuts preserving length; the image is
the cuts with empty support, with *quantitative* replica criterion.
Compatibility with rectangle product uses active columns.

All observation widths here are strictly positive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {N C D : Ac.{0}} [Tensor N]
  [Abel C] [Measured C] [Abel D] [Measured D]

section

variable {F : AF N C} {G : AF N D} {S : Store.{0}}

/-- Passive/active link with quantitative replica descent. -/
structure Link (p : Porthole F) (q : Porthole G) (ctrl : q.ten.Controller S) where
  e : p.Emb q
  free {X} (U : Sb (F X)) : ctrl.Supports ⊥ (e.sb U)
  replica {X} (a : Sb (G X)) {m n} (h : Disjoint (S.act m ⊤) (S.act n ⊤)) :
    ∃ U, dist a (e.sb U) ≤ dist ((ctrl.run m).wireSb a) ((ctrl.run n).wireSb a)

variable {p : Porthole F} {q : Porthole G} {ctrl : q.ten.Controller S}

namespace Link

variable (L : Link p q ctrl)

theorem free_iff {X} (a : Sb (G X)) :
    ctrl.Supports ⊥ a ↔ ∃ U, L.e.sb U = a := by
  constructor
  · intro ha
    obtain ⟨m, n, h⟩ := S.split
    obtain ⟨U, hU⟩ := L.replica a h
    have eq : (ctrl.run m).wireSb a = (ctrl.run n).wireSb a :=
      ha (fun _ hr => by rw [le_bot_iff.mp hr, S.act_bot, S.act_bot])
    rw [eq, dist_self, dist_le_zero] at hU
    exact ⟨U, hU.symm⟩
  · rintro ⟨U, rfl⟩
    exact L.free U

theorem free_map {X Y} (f : Mor (F X) (F Y)) :
    ctrl.stored.Supports ⊥ (L.e.map f) := by
  rw [← ctrl.supports_graph_iff, ← L.e.graph]
  exact L.free _

end Link
end

/-- A choice of depth units. -/
structure Units where
  depth : ℝ → ℝ
  positive : 0 < depth 1
  depth_eq : ∀ d, depth d = depth 1 * d

namespace Units

abbrev standard : Units := ⟨fun d => d, one_pos, fun d => (one_mul d).symm⟩

abbrev scaled (a : ℝ) (ha : 0 < a) : Units :=
  ⟨fun d => a * d, (mul_one a).symm ▸ ha, fun _ => by rw [mul_one]⟩

theorem mono (u : Units) : Monotone u.depth := by
  intro c d le
  rw [u.depth_eq c, u.depth_eq d]
  exact mul_le_mul_of_nonneg_left le u.positive.le

theorem pos (u : Units) {d} (hd : 0 < d) : 0 < u.depth d :=
  (u.depth_eq d).symm ▸ mul_pos u.positive hd

end Units

variable [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [Wires.ExtensionKit.{0,0}]

/-- Passive window interface with unit choice. -/
structure Flame (B : Cloud) [B.Central] (F : TFun B.N (FB C)) (u : Units) where
  link {d} (hd : 0 < d) : Link (port F (u.pos hd)) (B.R.port hd) (B.R.controller d)
  down_push {c d X} (hc : 0 < c) (le : c ≤ d) (U : Sb (win (u.depth d) (F X))) :
    (link hc).e.sb ((down _ (u.mono le)).push U) =
      (B.W.down le X).push ((link (hc.trans_le le)).e.sb U)
  down_pull {c d X} (hc : 0 < c) (le : c ≤ d) (U : Sb (win (u.depth c) (F X))) :
    (link (hc.trans_le le)).e.sb ((down _ (u.mono le)).pull U) =
      (B.W.down le X).pull ((link hc).e.sb U)
  map_tau {d} (hd : 0 < d) (s) (X) :
    (link hd).e.map (tau (u.depth s) (win (u.depth d) (F X))) = tau s (B.W.eval d X)
  product {d} (hd : 0 < d) {X X' Y} (a : Mor (B.W.eval d X) (B.W.eval d X'))
      (U : Sb (win (u.depth d) (F X'))) (V : Sb (win (u.depth d) (F Y))) :
    a.range = (link hd).e.sb U →
    ((B.R.activeAt d).wr a Y).push
        ((link hd).e.sb ((gadget F (u.pos hd)).rectangle (⊤ : Sb (win (u.depth d) (F X))) V)) =
      (link hd).e.sb ((gadget F (u.pos hd)).rectangle U V)

namespace Flame

variable {B : Cloud} [B.Central] {F : TFun B.N (FB C)} {u} (L : Flame B F u)

include L in
theorem rank_eq (X : B.N) : rank F X = B.W.rank X :=
  (port_rank F (u.pos one_pos) X).symm.trans
    (((L.link one_pos).e.asSpec.rank_eq X).trans (B.R.port_rank _ X))

/-- Map a passive cut into active. -/
def cut {d} (hd : 0 < d) {X} (U : Sb (win (u.depth d) (F X))) : Sb (B.W.eval d X) :=
  (L.link hd).e.sb U

variable {d : ℝ} (hd : 0 < d) {X Y : B.N}

theorem cut_injective : Function.Injective (L.cut hd (X := X)) :=
  (L.link hd).e.injective

theorem cut_sup (s t : Sb (win (u.depth d) (F X))) :
    L.cut hd (s ⊔ t) = L.cut hd s ⊔ L.cut hd t :=
  (L.link hd).e.app_sup ..

theorem cut_push (α : Mor X Y) (s : Sb (win (u.depth d) (F X))) :
    L.cut hd (((win (u.depth d)).map (F.map α)).push s) =
    ((B.W.eval d).map α).push (L.cut hd s) :=
  (L.link hd).e.app_map α _

theorem cut_wr (s : Sb (win (u.depth d) (F X))) (Y : B.N) :
    L.cut hd ((gear F (u.pos hd)).c.wr s Y) = B.R.cyl Y (L.cut hd s) :=
  (L.link hd).e.cyl ..

theorem len_cut_div (s : Sb (win (u.depth d) (F X))) :
    (len B.C).sb (L.cut hd s) / d = (len C).sb s / u.depth d :=
  (L.link hd).e.asSpec.size _

end Flame

/-- Passive window interface, matching absolute lengths. -/
abbrev Candle (B : Cloud) [B.Central] (F : TFun B.N (FB C)) :=
  Flame B F .standard

namespace Flame

variable {B : Cloud} [B.Central] {F : TFun B.N (FB C)} (L : Candle B F)

theorem len_cut {d} (hd : 0 < d) {X} (U : Sb (win d (F X))) :
    (len B.C).sb (L.cut hd U) = (len C).sb U :=
  div_left_inj' hd.ne' |>.mp ((L.link hd).e.asSpec.size U)

end Flame

/-- Low actual interface. -/
structure Dock (B : Cloud) [B.Central] (F : TFun B.N (FB C))
    extends Flame B F .standard where
  full : F.Full
  faithful : F.Faithful
  maximal {X Y} (a : B.W.Mat X Y) : B.R.stored.Supports ⊥ a → ∃ f, B.W.wire.map f = a

end OAI.NumberTheory.Langlands.Low
