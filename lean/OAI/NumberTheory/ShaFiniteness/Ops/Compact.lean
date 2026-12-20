module

public import OAI.NumberTheory.ShaFiniteness.Ops.Relimit
public import OAI.NumberTheory.ShaFiniteness.Ops.WholeBin
public import OAI.NumberTheory.ShaFiniteness.Ops.PackLift
import OAI.NumberTheory.ShaFiniteness.Fee.Ends

/-!
# Compactness in the operations space

Use the single-bin case of reconstruction, on a sequence of models.
The budget coordinates to keep bounded are ordinary fees for the
requested menu. `CutMatch` on the state spaces uses exactly the lift
relation of the reconstruction. We do not need that every sequence
of states lifts to a state; for compactness, the key cases are cheap
cuts and optimizer cuts. For optimizer transfer at regular thresholds
we use both the one-sided degree control *and* the limit of values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology

variable [TapeTheory] [FlagTheory.{1}] {D : Script}

namespace FS

lemma opt_cut_price [BasicPriceTheory] (S : FS D)
    {p} (hp : Unram D.K p) {g : Levels} {Q : VPlace D.K p → S.State}
    (h : ∀ v, g.Supports (Q v)) (t) :
    S.tape.Opt (S.charges g Q) (g.hi - t) (cut (S.price Q) t : S.states).val := by
  rw [S.cut_price' hp h]
  exact S.tape.opt_hn ..

lemma eq_cut_price [BasicPriceTheory] (S : FS D)
    {p} (hp : Unram D.K p) {g : Levels} {Q : VPlace D.K p → S.State}
    (h : ∀ v, g.Supports (Q v)) {t} (ht : ContinuousAt (cut (S.price Q)) t)
    {X} (hx : S.tape.Opt (S.charges g Q) (g.hi - t) X) :
    X = (cut (S.price Q) t : S.states).val := by
  apply le_antisymm
  · rw [S.cut_price' hp h]
    exact hx.le_hn
  have lim : Tendsto (fun u => (cut (S.price Q) u : S.states).val)
      (𝓝[>] t) (𝓝 (cut (S.price Q) t : S.states).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (ht.tendsto.mono_left nhdsWithin_le_nhds)
  exact le_of_tendsto lim <| eventually_mem_nhdsWithin.mono fun _ hu =>
    (S.opt_cut_price hp h _).mono hx (sub_lt_sub_left hu _)

end FS

namespace Ops.Compact
open Pack

variable (S : ℕ → Model D)

def pack : Pack D where
  S n := (S n).toFS
  J _ := Unit
  bin n _ := (S n).wholeBin
  e := MonoidHom.id Gate
  respects n _ := (S n).respects_wholeBin (fun _ _ e => e)
  m := 1
  pos := zero_lt_one
  mass := by simp [FS.mass_wholeBin]
  mesh _ he := .of_forall fun _ _ => he.le

set_option backward.isDefEq.respectTransparency false in
lemma sum_eq {n} (f : (pack S).J n → ℝ) : ∑ j, f j = f () :=
  show ∑ j : Unit, f j = _ from by simp

lemma credits_le (f : Fee D) (n : ℕ) : (pack S).credits f n ≤ (S n).fee f := by
  rw [credits, sum_eq]
  change (S n).phi [] f ⊤ - (S n).phi [] f ⊥ ≤ _
  rw [(S n).phi_bot, sub_zero]
  exact (S n).valid_nil.phi_top (History.on_nil _) _

lemma mass_one : (pack S).m = 1 := rfl

abbrev Seq := ∀ n, (S n).states

def cuts (X : Seq S) : (pack S).Cuts := fun i => (X i.1).val

lemma good (X : Seq S) : (pack S).Good (cuts S X) :=
  fun i => (S i.1).good_wholeBin ((S i.1).good _)

lemma weight (X : Seq S) (n) :
    (pack S).wt (cuts S X) n = len (X n) := by
  rw [wt, sum_eq]
  exact (S n).wt_wholeBin _

lemma score (B : (pack S).Hist) (X : Seq S) (n) :
    (pack S).score B (cuts S X) n =
      (S n).tape.deg ((pack S).run B ⟨n,()⟩) (X n) := by
  rw [Pack.score, sum_eq]
  exact (S n).score_wholeBin ..

lemma value (B : (pack S).Hist) (w : ℝ) (n) :
    (pack S).value B w n = len ((S n).tape.sol ((pack S).run B ⟨n,()⟩) w) := by
  rw [Pack.value, sum_eq]
  exact (S n).value_wholeBin ..

lemma score_cheap (X : Seq S) (h : ∀ n, (S n).Cheap (X n)) (n) :
    (pack S).score [] (cuts S X) n = 0 := by
  rw [score]
  change (S n).tape.deg [] (X n) = 0
  rw [(S n).tape.deg_nil, (h n).raw.ht, neg_zero]

lemma bounded_cheap (X : Seq S) (h : ∀ n, (S n).Cheap (X n)) :
    (pack S).Bounded (cuts S X) where
  fine i := (S i.1).fine_wholeBin (h i.1).nice.toFine
  bound := ⟨0, .of_forall fun n => (score_cheap S X h n).ge⟩

variable {S} {T : FS D} (r : (pack S).Transfer T)

def matchCuts : CutMatch ultra (fun n => (S n).State) T.State where
  Rel X x := r.lift (cuts S X) = (x : T.states).val
  bot := r.lift_lo
  top := r.lift_hi
  sup {X _ Y _} h k :=
    (r.lift_sup (good S X) (good S Y)).trans (congrArg₂ _ h k)
  inf {X _ Y _} h k :=
    (r.lift_inf (good S X) (good S Y)).trans (congrArg₂ _ h k)
  trace {X _} h := by
    have t := r.len_lift (good S X)
    rw [h, mass_one, one_mul] at t
    exact t.congr (weight S X)

lemma lift_optimizer {B} (k : (pack S).Valid B) (w : ℝ) (X : Seq S)
    (h : ∀ n, (S n).tape.Opt ((pack S).run B ⟨n,()⟩) w (X n)) :
    T.tape.Opt (B.instCut r.lift) w (r.lift (cuts S X)) := by
  have hx : (pack S).Bounded (cuts S X) := {
    fine := fun i => (S i.1).fine_wholeBin ⟨(S i.1).good (X i.1), (h i.1).small⟩
    bound := ⟨-|w|, .of_forall fun n => by rw [score]; exact (S n).deg_nil_lb (h n)⟩ }
  exact r.opt_lift k hx w fun n => by rw [score, weight, value]; exact (h n).eq

variable [PriceTheory]

def relimit : Relimit ultra S T where
  m := matchCuts r
  move g {X x} h :=
    (r.lift_motion (good S X) g).trans (congrArg (T.tape.motion g) h)
  cheap X h := by
    have k := bounded_cheap S X h
    have n := r.nice_lift k (fun i => (S i.1).inv (X i.1))
    exact ⟨⟨_, n.mem_states⟩, rfl, r.cheap_lift k
      (tendsto_const_nhds.congr fun n => (score_cheap S X h n).symm)⟩
  optimizer {p} hp g x y hx hy samples free t ht := by
    let a (v : VPlace D.K p) (i : Fin g.n) := cuts S (fun n => cut (x n v) (g i.succ))
    have valid := valid_rounds hp g (a := a)
      (fun v i => bounded_cheap S _ (fun n => free n v i))
    change r.lift (cuts S (fun n => cut ((S n).price (x n)) t)) = _
    apply T.eq_cut_price hp hy ht
    rw [← r.lift_rounds g (a := a) y samples]
    apply lift_optimizer r valid
    intro n
    have eq : (pack S).run (g.rounds a) ⟨n,()⟩ = (S n).charges g (x n) := by
      rw [run, g.instCut_rounds, (S n).charges_eq]
      rfl
    rw [eq]
    exact (S n).opt_cut_price hp (hx n) t

variable [RebuildTheory]

theorem compact {p} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    let site := fun w : Requested D M => w.val.site hp M
    ∃ need : Set (Fee D), need.Countable ∧ ∀ m : ℕ → Requested D M,
      (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in ultra, (site (m n)).budget b ≤ C) →
      ∃ t, Nonempty (Ops.Transfer ultra (site ∘ m) (site t)) := by
  let ord (a : M) : Fee D := .ordinary a.val
  refine ⟨Set.range ord, Set.countable_range _, ?_⟩
  intro m h
  let S n := (m n).val
  have fits : (pack S).Fits M := by
    refine ⟨fun n => (m n).property, ?_⟩
    intro a
    have valid : (ord a).Valid M := Fee.valid_ordinary a.property
    obtain ⟨C, k⟩ := h _ (Set.mem_range_self a)
    exact ⟨C, k.mono fun n hn => (credits_le S (ord a) n).trans
      (((S n).budget_valid valid).symm.trans_le hn)⟩
  obtain ⟨T, e, ⟨r⟩⟩ := RebuildTheory.rebuild _ fits
  apply (relimit r).compact hp e.ge
  intro f hf ε he
  filter_upwards [r.fee (hf.mono e.ge) ε he] with n hn
  rw [mass_one, one_mul] at hn
  exact hn.trans (add_le_add (credits_le S f n) le_rfl)

end Ops.Compact
end OAI.NumberTheory.ShaFiniteness
