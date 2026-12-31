module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Transceiver.Settle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Walkie

/-!
# Row test implies local radio
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith Mirror
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
variable [U.CI] {N : Ac.{0}} [Tensor N] [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)

variable {z : Raw U R} {l : Sleeve r.stage z} (band : l.Band) (s : Walkie D l)

def tx (x : Fin 2 → M.Mat) : M.Probe l.s.slot := fun j => ∑ k, band j k • x k

abbrev send (o : Port D s.X) (x : Fin 2 → M.Mat) :=
  t.Settle l.s s.g (Socket.pin s.X) o (tx band x)

structure Rows : Prop where
  fits : Fits l s.g
  fee (p x b) : (s.k.seat p x b).c = s.k.fee
  offer (o x) : s.k.Offer (gain π) x o → ∃ f, t.send band s o x f
  duo (o o' x) : s.k.Duo x o o' → ∃ f f',
    t.send band s o x f ∧ t.send band s o' x f' ∧ ∀ i j, (f i j).Opp (f' i j)

def gather (w : Tree) (f : w.pos → Fin l.n → l.s.slot → Dial M I G)
    (i : w.choice (Fin l.n)) (k : (l.s.word w).slot) :=
  let j := keys l.s w k
  f j.1 (w.axis i j.1) j.2

abbrev rows (w : Tree) (x : M.Probe w.channel) (a : w.pos → Port D s.X)
    (f : w.pos → Fin l.n → l.s.slot → Dial M I G) :=
  ∀ i, t.send band s (a i) (fun k => x (i,k)) (f i)

abbrev sock (w : Tree) := (Socket.pin s.X).word w

attribute [local instance_reducible] Sheet.word Sheet.col

variable [Abel N] [Measured N] [Booth r.stage]

variable {t band s}
variable {w : Tree} {x : M.Probe w.channel} {a : w.pos → Port D s.X}
variable {f : w.pos → Fin l.n → l.s.slot → Dial M I G}

lemma rows.word (h : t.rows band s w x a f) :
    t.Settle (l.s.word w) (w.grade s.g) (sock s w) (wordPort w a)
      (signal l band w x) (gather w f) := by
  induction w with
  | leaf => exact h ()
  | pair w v h₁ h₂ =>
    let y : M.Probe w.channel := fun p => x (.inl p.1,p.2)
    let u : M.Probe v.channel := fun p => x (.inr p.1,p.2)
    have b₁ := h₁ (x := y) (a := a ∘ Sum.inl) (f := f ∘ Sum.inl) fun i => h (.inl i)
    have b₂ := h₂ (x := u) (a := a ∘ Sum.inr) (f := f ∘ Sum.inr) fun i => h (.inr i)
    rw [show signal l band (w.pair v) x = Sum.elim (signal l band w y) (signal l band v u)
          from funext (by rintro (_|_) <;> rfl),
      show gather (w.pair v) f = fun i =>
        Sum.elim (gather w (f ∘ Sum.inl) (ofLex i).1) (gather v (f ∘ Sum.inr) (ofLex i).2)
      from funext fun i => funext (by rintro (_|_) <;> rfl)]
    exact b₁.pair b₂

lemma rows.play (h : t.rows band s w x a f) (c : Col) :
    ∃ j : s.Panel w c, s.Reads band H x a j ∧
    ∀ i, (∀ k, (gather w f i k).Reads U π (signal l band w x k)) ∧
      t.bench.Scores (gather w f i) (j.h i) := by
  have v := h.word.col c
  obtain ⟨j,q,d,p⟩ := v.grid
  refine ⟨j,⟨v.valid,q,?_⟩,fun i => ⟨(v.buttons i).reads,p i⟩⟩
  exact fun K => (d K).trans (t.output_price _ _ v.valid _ (strict_compare s.X w c) K)

lemma Rows.talk (h : t.Rows band s) :
    s.Ready band H (gain π) (fun _ _ => b.IsClear) where
  fits := h.fits
  fee := h.fee
  offer w c x a p := by
    choose f hf using fun i => h.offer _ _ (p i)
    obtain ⟨j,q,-⟩ := (show t.rows band s w x a f from hf).play c
    exact ⟨j,q⟩
  duo w c x a a' p := by
    choose f f' hf hf' opp using fun i => h.duo _ _ _ (p i)
    obtain ⟨j,q,v⟩ := (show t.rows band s w x a f from hf).play c
    obtain ⟨j',q',v'⟩ := (show t.rows band s w x a' f' from hf').play c
    exact ⟨j,j',q,q',fun i => t.ready.opp _ _ _ _ _ (v i).1 (v' i).1
      (fun _ => opp ..) _ _ (v i).2 (v' i).2⟩
  frost w c := by
    obtain ⟨f,k⟩ := h.offer _ 0 (.idle rfl)
    have v : t.rows band s w 0 (fun _ => .idle ..) (fun _ => f) := fun _ => k
    have e : ((sock s w).col c).White =
        (fun K => ClearCut ((compare s.X w c).hom.push K)) :=
      funext fun K => propext (Socket.white_iff _ _ (strict_compare s.X w c) K)
    rw [← e]
    exact (v.word.col c).frost

variable (t band) (X : Clear U R) (g : Grading z (amber U R X) (Fin l.n))

abbrev Clocked (o : Port D X) (x : M.Probe l.s.slot) :=
  t.Settle l.s g (Socket.pin X) o x

lemma build_walkie (fits : Fits l g)
    (off : t.Clocked X g (.idle ..) 0 (fun _ _ => .idle))
    (on : ∀ (p : Bool) (x : M.Probe l.s.slot), ∃ (o : Port D X) (c d : Fin l.n → ℝ),
      o.c = t.bench.ampl ∧
      t.Clocked X g o x (fun i => tests p x (c i) (d i) none) ∧
      ∀ (u : I → TimeGroup G) (v : TimeGroup G), Tendsto u U.f (𝓝 v) →
        t.Clocked X g (o.move u) (fun j => x j * gain π v)
          (fun i => tests p x (c i) (d i) (some u))) :
    ∃ s : Walkie D l, s.Ready band H (gain π) (fun _ _ => b.IsClear) := by
  choose o c d e hf moved using on
  let s : Walkie D l :=
    ⟨X,g,t.bench.ampl,fun p y a => o a (tx band (fun i => y i • p.val))⟩
  have quiet : t.send band s (.idle ..) 0 (fun _ _ => .idle) := by
    unfold send
    rw [show tx band 0 = 0 from funext fun _ => by simp [tx]]
    exact off
  refine ⟨s,Rows.talk (t := t) ⟨fits,fun _ _ _ => e ..,?_,?_⟩⟩
  · intro _ x h
    cases h with
    | idle h => subst x; exact ⟨_,quiet⟩
    | raw p y a h =>
        rw [funext h]
        exact ⟨_,hf a _⟩
    | moved p y a u v _ hv h =>
        unfold send
        have : tx band x = fun j => tx band (fun i => y i • p.val) j * gain π v := by
          ext j : 1
          simp only [tx,h,Finset.sum_mul,smul_mul_assoc]
        rw [this]
        exact ⟨_,moved a _ u v hv⟩
  · intro _ _ x h
    cases h with
    | idle h => subst x; exact ⟨_,_,quiet,quiet,fun _ _ => .idle⟩
    | pair p y a h =>
        rw [funext h]
        exact ⟨_,_,hf a _,hf (!a) _,fun _ _ => .test ..⟩

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
