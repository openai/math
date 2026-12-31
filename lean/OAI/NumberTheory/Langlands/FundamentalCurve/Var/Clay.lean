module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Kiln

/-!
# Outer bench, readouts, hiring
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open ArithmeticIntersections Arith Spindle Tender Filter Topology Glaze

section
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {M : ModeAlg} {G : Type} [TopologicalSpace G]

lemma row_limit [RegularSpace G] [WeaklyLocallyCompactSpace G]
    {z : (Σ _ : J, I) → G} {x} (h : Tendsto z (last V U).f (𝓝 x)) :
    ∃ y, Tendsto y V.f (𝓝 x) ∧
      ∀ᶠ j in V.f, Tendsto (fun i => z ⟨j,i⟩) U.f (𝓝 (y j)) := by
  obtain ⟨s,hc,hs⟩ := exists_compact_mem_nhds x
  have : ∀ᶠ j in V.f, ∃ y, Tendsto (fun i => z ⟨j,i⟩) U.f (𝓝 y) := by
    filter_upwards [V.eventually_bind.mp (h.eventually (eventually_mem_set.mpr hs))] with j hj
    obtain ⟨y,_,hy⟩ := hc.ultrafilter_le_nhds (U.ultra.map (fun i => z ⟨j,i⟩))
      (le_principal_iff.mpr hj)
    exact ⟨y,hy⟩
  obtain ⟨y,hy⟩ := this.choice
  exact ⟨y,of_tendsto_last hy h,hy⟩

def Dial.row (j : J) : Dial M (Σ _ : J, I) G → Dial M I G
  | .idle => .idle
  | .test p x c d z => .test p x c d (z.map fun f i => f ⟨j,i⟩)

variable [T2Space G] [CompactSpace G] {π : TimeGroup G → M.Mat}

lemma Dial.Reads.row_limit (hπ : Continuous π)
    {d : Dial M (Σ _ : J, I) G} {x} (h : d.Reads (last V U) π x) :
    ∃ y, Tendsto y V.f (𝓝 x) ∧ ∀ᶠ j in V.f, (d.row j).Reads U π (y j) := by
  cases d with
  | idle => exact ⟨_,tendsto_const_nhds,.of_forall fun _ => h⟩
  | test _ u _ _ z =>
    cases z with
    | none => exact ⟨_,tendsto_const_nhds,.of_forall fun _ => h⟩
    | some z =>
      rw [Dial.Reads] at h
      obtain ⟨hc,w,hw,rfl⟩ := h
      obtain ⟨y,hy,k⟩ := Var.row_limit hw
      have c : Continuous fun a : TimeGroup G => Real.sqrt a.scale • (u * π a) := by fun_prop
      exact ⟨_,(c.tendsto w).comp hy,k.mono fun j hj => ⟨hc,y j,hj,rfl⟩⟩

lemma row_reads (hπ : Continuous π) {ι : Type} [Finite ι] {d : ι → Dial M (Σ _ : J, I) G}
    {x : M.Probe ι} (h : ∀ i, (d i).Reads (last V U) π (x i)) :
    ∃ y : J → M.Probe ι, Tendsto y V.f (𝓝 x) ∧
      ∀ᶠ j in V.f, ∀ i, ((d i).row j).Reads U π (y j i) := by
  choose f hf k using fun i => (h i).row_limit hπ
  exact ⟨fun j i => f i j, tendsto_pi_nhds.mpr hf, eventually_all.mpr k⟩

end

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

namespace Terrace
variable (P : Terrace Q g V)
variable {m n : Machine L.P} {w v : Ctx Noise} {E F : Clear U R}

@[instance_reducible]
def bench : Bench M P.rack D where
  ampl ji := Q.H.gain ji.2
  seat x p y c d := powder (P.tile (.leaf x)) (fun j => (P.S j).bench.seat x p y c d)

lemma shift (x p y c d ji) :
    (P.bench.seat x p y c d).c ji = c * P.bench.ampl ji + d :=
  (P.S ji.1).switch.cost ..

lemma echo_play (x) (d : Dial M (Σ _ : J, I) G) :
    Echoes (P.tile (.leaf x)) (fun j => (P.S j).bench.play x (d.row j)) (P.bench.play x d) := by
  cases d with
  | idle => exact ⟨rfl, HEq.rfl⟩
  | test _ _ _ _ z => cases z <;> exact ⟨rfl, HEq.rfl⟩

lemma echo_run (w : Ctx Noise) (d : w.pos → Dial M (Σ _ : J, I) G) :
    Echoes (P.tile w) (fun j => (P.S j).bench.run w (Dial.row j ∘ d)) (P.bench.run w d) := by
  induction w using Ctx.induction with
  | one => exact ⟨rfl, HEq.rfl⟩
  | leaf x => exact P.echo_play x (d ())
  | pair _ _ l r =>
    have k := (l (d ∘ Sum.inl)).tensor (r (d ∘ Sum.inr))
    exact k

abbrev morning (w : Ctx Noise) (E) (d : w.pos → Dial M (Σ _ : J, I) G) (j : J) :=
  (P.S j).bench.batch w E (Dial.row j ∘ d)

lemma echo_batch (w E d) :
    Echoes (P.tileAmp w E) (P.morning w E d) (P.bench.batch w E d) :=
  (P.echo_run w d).tensor ⟨rfl,HEq.rfl⟩

lemma seat_hard (x p y c d) (hc : 0 < c) :
    Hard (P.bench.seat x p y c d) := by
  have k : Echoes (P.tile (.leaf x)) (fun j => (P.S j).bench.seat x p y c d)
      (P.bench.seat x p y c d) := ⟨rfl,HEq.rfl⟩
  refine k.hard (.of_forall fun j => ?_) (fun j => (P.S j).switch.finite p y c d)
  obtain ⟨_,_,_,h⟩ := (P.S j).switch.test p y c d hc
  exact h.hard

variable [U.CI]

abbrev Grade (w E) := Degree (Sb (P.rack.rawRoom w E))

def Fired (x : M.Probe w.pos) (φ : P.Grade w E) :=
  ∃ d, (∀ i, (d i).Reads (last V U) Q.π (x i)) ∧ P.bench.Scores d φ

variable [NozzleAPI]

omit [TopologicalSpace G] in
private lemma record {A : Clear (last V U) R} {a : Nozzle D A} (h : Hard a)
    {C} (e : IsoA (Dye A) C) (he : e.IsRefl) :
    ∃ φ : Degree (Sb C), ∀ k, φ (e.hom.push k) = a.d k := by
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨a.degree,fun k => (congrArg a.degree (Mor.aid_push k)).trans
    (a.degree_apply h.valid.degreeOK _)⟩

variable [T2Space G] [CompactSpace G] [OnClock D] [ChargeTensorAPI]
variable {d : w.pos → Dial M (Σ _ : J, I) G} {x : M.Probe w.pos}

lemma morning_hard (hd : ∀ i, (d i).Reads (last V U) Q.π (x i)) (E) :
    ∀ᶠ j in V.f, Hard (P.morning w E d j) := by
  obtain ⟨_,_,h⟩ := row_reads Q.continuous hd
  filter_upwards [h] with j hj
  obtain ⟨_,hr,_⟩ := (P.S j).launch true (d := Dial.row j ∘ d) hj E
  exact hr.hard

lemma batch_hard (hd : ∀ i, (d i).Reads (last V U) Q.π (x i)) (E) :
    Hard (P.bench.batch w E d) :=
  (P.echo_batch ..).hard (P.morning_hard hd E)
    (fun j => (P.S j).finite _ _ _)

lemma exists_score (hd : ∀ i, (d i).Reads (last V U) Q.π (x i)) (E) :
    ∃ φ : P.Grade w E, P.bench.Scores d φ :=
  record (P.batch_hard hd E) _ (P.room_refl w E)

lemma exists_fired (w E) (x) : ∃ φ : P.Grade w E, P.Fired x φ := by
  let d : w.pos → Dial M (Σ _ : J, I) G := fun i => .test true (x i) 1 0 none
  have h (i) : (d i).Reads (last V U) Q.π (x i) := ⟨one_pos,rfl⟩
  obtain ⟨φ,hφ⟩ := P.exists_score h E
  exact ⟨φ,d,h,hφ⟩

lemma fired_settled {φ : P.Grade w E} (hφ : P.Fired x φ) :
    φ ⊤ = 0 ∧ ∀ k, φ k ≤ 0 := by
  obtain ⟨d,h,hs⟩ := hφ
  have ha := P.batch_hard h E
  constructor
  · have g := hs ⊤
    rw [Mor.push_top, Mor.epic_iff_range.mp (IsoA.hom_epic _)] at g
    rw [g, ← Nozzle.degree_apply _ ha.valid.degreeOK, ha.degree_top]
  · intro k
    rw [← (P.rack.roomIso w E).hom_epic.push_pull k, hs,
      ← Nozzle.degree_apply _ ha.valid.degreeOK]
    exact ha.nonpos _

lemma tendsto_score (hd : ∀ i, (d i).Reads (last V U) Q.π (x i))
    {φ : P.Grade w E} (hφ : P.bench.Scores d φ)
    {α : Type} (K : CutTilt α) (s : α → ∀ j, Sb ((P.S j).rack.room w E)) (t : ℝ) :
    Tendsto (fun j => buy (P.morning w E d j) t (K.refMap fun x => s x j)) V.f
      (𝓝 ((φ + (K.refMap fun x => (P.emblazon w E).paint (s x)).charges).capacity ⊤ t)) :=
  (P.echo_batch ..).tendsto_buy (P.morning_hard hd E) (P.batch_hard hd E)
    (P.emblazon w E) _ (P.room_refl w E) φ hφ K s t

end Terrace
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
