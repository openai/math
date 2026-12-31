module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Word
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Switch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Make
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Bench

/-!
# Station

Single index packet for the variation construction: one session,
two reserved placements, realization as a rack, and pricing for
dial runs.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {g : Gallery L} {A B : Shape}
  {X Y Z C E F : Clear U R}
  {s : Session g A.pos} {t : Session g B.pos}
  {a : Nozzle D X} {b : Nozzle D Y}

/-- Which placement to use (idle has either option). -/
def Dial.side {I G : Type} (p : Bool) : Dial M I G → Bool
  | .idle => p
  | .test q .. => q

/-- One index datum. -/
structure Station (Q : Vault D L) (g : Gallery L) where
  single : Session g Unit
  seat : single.Twin
  switch : Q.Switch seat

namespace Station
variable {Q : Vault D L} (S : Station Q g)

@[instance_reducible]
def rack : Rack (Clear U R) U R where
  slot _ := Q.seatSlot S.single
  amp := TFun.id _

@[instance_reducible]
def bench : Bench M S.rack D where
  seat _ := S.switch.seat
  ampl := Q.H.gain

abbrev session (w : Ctx Noise) : Session g w.pos :=
  Session.word w (fun _ => S.single)

abbrev twin (w) : (S.session w).Twin :=
  Session.Twin.word w (fun _ => S.seat)

end Station

/-- Built-in passive on a word. -/
abbrev coins {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
    (L : Arc M N) (w : Ctx Noise) :=
  w.eval (fun _ => L.B.coin)

namespace Station
variable {Q : Vault D L} (S : Station Q g)

abbrev slotPack (w) : Pack (S.session w) (coins L w) (w.eval S.rack.slot) :=
  Pack.word w (fun _ => Q.chairPack S.single)

abbrev pack (w) (E) : Pack (S.session w) (coins L w ⊗ₒ E) (S.rack.room w E) :=
  (S.slotPack w).amp E

def range : Set g.Addr := {x | ((), x) ∈ S.seat.openAir}

lemma cover (w : Ctx Noise) {m} (b : Book g w.pos m)
    (h : ∀ i, b.adr i ∈ S.range) :
    b.support ⊆ (S.twin w).openAir := by
  rintro _ ⟨i,rfl⟩
  exact Session.Twin.open_word w (fun _ => S.seat) _ _ (h i)

variable [OnClock D]

lemma cofinal [SurfaceTheorem] [U.CI] [NozzleAPI] (Q : Vault D L)
    {A : Set g.Addr} (h : A.Finite) :
    ∃ S : Station Q g, A ⊆ S.range := by
  obtain ⟨s,T,g⟩ := Session.stage_twin Q.variation (h.image fun x => ((),x))
  exact ⟨⟨s,T,(Q.exists_switch T).some⟩, fun x hx => g ⟨x,hx,rfl⟩⟩

lemma finite (w) (E) (d : w.pos → Dial M I G) (i : I) :
    FiniteAt (S.bench.batch w E d) i := by
  suffices FiniteAt (S.bench.run w d) i from this.tensor ((hard_idle _).finite i)
  induction w using Ctx.induction with
  | one => exact (hard_idle _).finite i
  | pair w w' l r => exact (l (d ∘ Sum.inl)).tensor (r (d ∘ Sum.inr))
  | leaf x =>
    change FiniteAt (S.bench.play x (d ())) i
    cases d () with
    | idle => exact (hard_idle _).finite i
    | test p v c b z =>
      have hf := S.switch.finite p v c b i
      cases z with
      | none => exact hf
      | some z => exact hf.move z

private lemma action (x : Noise) (p : Bool) (d : Dial M I G) (v : M.Mat)
    (h : d.Reads U Q.π v) :
    ∃ r : Q.H.Pulse .leaf,
      Q.Launch (Q.chairPack S.single) S.seat (fun _ => d.side p) r (S.bench.play x d) ∧
      Q.H.column r = M.twin v ∧ (Q.H.live r = false → d = .idle) := by
  cases d with
  | idle =>
    have : v = 0 := h
    subst v
    obtain ⟨r,hr,k⟩ := Q.idle_chair S.seat (fun _ => p)
    exact ⟨r,k,(Q.sound.off r hr).1,fun _ => rfl⟩
  | test q u c b z =>
    cases z with
    | none =>
      rw [Dial.Reads] at h
      obtain ⟨hc,rfl⟩ := h
      obtain ⟨r,h1,h2,h3⟩ := S.switch.test q v c b hc
      exact ⟨r,h3,h2,by simp [h1]⟩
    | some z =>
      rw [Dial.Reads] at h
      obtain ⟨hc,w,hw,rfl⟩ := h
      obtain ⟨r,h1,h2,h3⟩ := S.switch.test q u c b hc
      obtain ⟨r',hr⟩ := Q.spin r hw
      refine ⟨r',h3.move hw hr,?_,by simp [hr.live,h1]⟩
      rw [hr.col, h2]
      exact Matrix.ext fun i j => Q.turn_right w _ i j

variable [ChargeTensorAPI] [U.CI] [NozzleAPI]

lemma launch_slots (p : Bool) {w : Ctx Noise} {d : w.pos → Dial M I G} {x : M.Probe w.pos}
    (h : ∀ i, (d i).Reads U Q.π (x i)) :
    ∃ r : Q.H.Pulse w.shape,
      Q.Launch (S.slotPack w) (S.twin w) (Dial.side p ∘ d) r (S.bench.run w d) ∧
      Q.H.column r = M.col x ∧ (Q.H.live r = false → ∀ i, d i = .idle) := by
  induction w using Ctx.induction with
  | one =>
    obtain ⟨r,_,k⟩ := Q.idle_one (S.twin .one) (Dial.side p ∘ d)
    exact ⟨r,k,Matrix.ext fun i => Empty.elim i,fun _ i => Empty.elim i⟩
  | leaf z =>
    obtain ⟨r,k,g,m⟩ := S.action z p _ _ (h ())
    exact ⟨r,k,g,fun h _ => m h⟩
  | pair w w' l r =>
    obtain ⟨u,k,g,m⟩ := l (d := d ∘ Sum.inl) (x := x ∘ Sum.inl) (fun i => h _)
    obtain ⟨v,k',g',m'⟩ := r (d := d ∘ Sum.inr) (x := x ∘ Sum.inr) (fun i => h _)
    obtain ⟨j,hj⟩ := Q.chord u v
    refine ⟨j,Vault.Launch.pair (Dial.side p ∘ d) k k' hj,?_,?_⟩
    · rw [hj.col,g,g']
      exact Matrix.ext fun i _ => by cases i <;> rfl
    · rw [hj.live, Bool.or_eq_false_iff]
      rintro ⟨a,b⟩ (i|i)
      · exact m a i
      · exact m' b i

lemma launch (p : Bool) {w : Ctx Noise} {d : w.pos → Dial M I G} {x : M.Probe w.pos}
    (h : ∀ i, (d i).Reads U Q.π (x i)) (E) :
    ∃ r : Q.H.Pulse w.shape,
      Q.Launch (S.pack w E) (S.twin w) (Dial.side p ∘ d) r (S.bench.batch w E d) ∧
      Q.H.column r = M.col x ∧ (Q.H.live r = false → ∀ i, d i = .idle) := by
  obtain ⟨r,k,h⟩ := S.launch_slots p h
  exact ⟨r,k.amp E,h⟩

end Station
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
