module

public import OAI.NumberTheory.Langlands.LatticeModifications.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Shield
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Yaw.Chip

/-!
# Shield transfer on the raft

For the target speaker, allow a proxy; calibration of all sticky
cuts then gives chamber facts on the proxy, still testing pick gap
at the original speaker.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open LongBridge

section

/-- Honest sending implies any picking test. -/
lemma covers_of_le {A : Type} [GeneralizedBooleanAlgebra A]
    {μ : A → ℝ} {Ω : A} {T : LongBridge.Scope μ Ω} {k : T.R.Pick}
    {g : PIT.Fog I} {X : g.world} {a b : T.R.T → Sb X}
    (le : ∀ᶠ t in T.R.U.f, a t ≤ b t) : Covers T k a b := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [le] with t h
  rw [(g.ν_eq_zero _).mpr ((PIT.Fog.le_iff_defect ..).mp h), ENNReal.zero_div]

variable (Q) (T : Clerk.Scope Ω)
variable {a b : Client M}

/-- Bridge to a proxy speaker. -/
def deck (i : Mor (voice r L a) (voice r L b)) (d : Bool) (f : e.P.O.Fee) :
    Chamber T (dial Q) where
  Y := voice r L b
  cabin := booth Q i d f
  high j t m := heard r b (schedule Q T d f j t m false)
  low j t m := heard r b (schedule Q T d f j t m true)

lemma posts_id (a : Client M) : Posts (aid (voice r L a)) (heard r a) :=
  ⟨Mor.IsIso.aid _, fun _ _ => by simp⟩

namespace Grant

variable {Q} {offers : e.O.Sale → Prop} (G : Grant Q paint offers)
variable {d : Bool} {f g : e.P.O.Fee} {j : ℚ} {q : ℕ → Pane.Grid}
include G

lemma ablaze [PrintingKit]
    {i : Mor (voice r L a) (voice r L b)}
    (p : Posts i (heard r b)) (ha : Helm Q a d f j q) :
    ∀ l ∈ Set.Ioc 0 j, (deck Q T i d f).Lit (clock e) l := by
  intro l hl
  refine ⟨p.iso, ha.fence _ hl, ?_⟩
  obtain ⟨_, z⟩ := ha.fly
  obtain ⟨_, hn, h⟩ := G.bank.plume G.funded.stable z d ha.valid
  exact ⟨_, hn, (T.season.eventually (h l hl.1)).mono (fun _ hz _ => (hz _ p).2)⟩

lemma rail {i : Mor (voice r L a) (voice r L b)}
    (p : Posts i (heard r b)) (ha : Helm Q a d f j q) :
    (deck Q T i d f).cabin.top = heard r b (Q.screen (e.toll d f)) :=
  (G.bank.trunk G.funded.stable ha.fly.choose_spec d ha.valid p).high

variable {z proxy : Client M}

lemma sends (ha : Helm Q a d f j q) (hz : Helm Q z d g j q)
    {i : Mor (voice r L z) (voice r L proxy)} (p : Posts i (heard r proxy))
    {o : Mor (voice r L a) (voice r L proxy)} (pad : Paddles Q d f g o) :
    ∀ l ∈ Set.Ioc 0 j, (deck Q T (aid (voice r L a)) d f).Sends (deck Q T i d g) l o := by
  intro l hl
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl.1
  have h := T.season.eventually (pad.deadlines hp)
  constructor
  · rw [G.rail T (posts_id _) ha, G.rail T p hz]
    exact pad.toll
  · exact fun _ => covers_of_le (h.mono (fun _ hz => hz _ false))
  · exact fun _ => covers_of_le (h.mono (fun _ hz => hz _ true))

/-- One step at a fixed picker, positive aperture and
requested shield ε. Source edge voices speak for themselves;
target rail cuts may be the proxy's, but target PickGap is for z. -/
lemma lift_gap [PrintingKit] [LongBridge.Shield]
    (jp : 0 < j) (tim : (clock e).Timed j q)
    (k : T.R.Pick) {ε : ℝ} (hn : 0 ≤ ε)
    {ι : Type} [Fintype ι] {a : ι → Client M}
    (ha : ∀ i, Helm Q (a i) d f j q) (hz : Helm Q z d g j q)
    {i : Mor (voice r L z) (voice r L proxy)} (p : Posts i (heard r proxy))
    {o : ∀ i, Mor (voice r L (a i)) (voice r L proxy)}
    (pad : ∀ i, Paddles Q d f g (o i)) (land : Lands Q T k d j f g o)
    (short : ∀ i, (ship Q d f (a i)).PickGap T q k ε) :
    (ship Q d g z).PickGap T q k ε := by
  obtain ⟨_, hb, h⟩ := (toll_small (d := d) G.bank.basic.eagle hz.valid).bound
  exact Shield.one
    (a := fun u => deck Q T (aid (voice r L (a u))) d f) (z := deck Q T i d g)
    G.ci (clock_valid G.bank.basic.eagle) jp tim hn o
    (fun u => G.ablaze T (posts_id _) (ha u)) (G.ablaze T p hz)
    (fun u => (ha u).plays T k) (hz.plays T k)
    (fun u => G.sends T (ha u) hz p (pad u))
    land short ⟨_, hz.prior T k hb h⟩

end Grant
end

/-!
# Toll shield induction

Cut the live fee into many chips so that below D chips the shield
holds by free view with toll allowance. Pass the shield up one
chip at a time by the raft.
-/

namespace Grant

variable [PrintingKit] [LengthComplete (window Q).dial.D] [LongBridge.Shield]
variable {offers : e.O.Sale → Prop} (G : Grant Q paint offers)
variable (raft : Raft Q paint)
variable {j : ℚ} {q} (tim : (clock e).Timed j q)
variable (T : Clerk.Scope Ω) (k : T.R.Pick)
variable {ε : ℝ} (he : 0 < ε) {d : Bool} {x y : Qty} {f : e.P.O.Fee}

include G raft tim he

/-- For a chip meeting cost condition bd: charge
any number n by induction. Designate a marker pinned by
the target speaker, call the Raft with exactly this marker
and mass, then post to proxy by swap. -/
lemma row (b : Broad e r paint x j) (yaw : Yaw Q d y f)
    {D : ℕ} (big : e.P.O.dim < D)
    (bd : ∀ n : ℕ, n < D → ∀ i, e.toll d (n • f) i ≤ ε) (n : ℕ) :
    ∀ a, Caller r (x + n • y) a → (ship Q d (n • f) a).PickGap T q k ε := by
  have v := G.bank.basic.eagle
  have fund := yaw.fund v b
  have h (n : ℕ) {a} := G.helm (a := a) d (fund n).valid tim ((fund n).broad v G.hue)
  induction n with
  | zero =>
    intro a ha
    exact (h 0 ha).prior T k he.le (bd 0 (Nat.zero_lt_of_lt big))
  | succ n ih =>
    intro a ha
    have top := h _ ha
    rcases lt_or_ge (n + 1) D with lt|ge
    · exact top.prior T k he.le (bd _ lt)
    obtain ⟨⟨m, c, y⟩, p⟩ := ha
    have pin : Pinned r m := Pinned.ord y.ord (G.trim ▸ y.ord.trim)
    obtain ⟨a', z, u, y', p', o, pad, land⟩ := raft d b yaw big ge pin y.nonneg T k
    obtain ⟨i, iso, g⟩ := G.bank.wind.swap.words y y' (Or.inl ⟨p, p'⟩)
    have post : Posts i (heard r z) := ⟨iso, fun P h => g P (h _)⟩
    have call := fun i => (show Caller r _ _ from ⟨⟨_, _, (u i).1⟩, (u i).2⟩)
    exact G.lift_gap T (by exact_mod_cast b.pos) tim k he.le
      (fun i => h _ (call i)) top post pad land (fun i => ih _ (call i))

/-- Hence for any billable yaw by subdivision. -/
lemma horizon (fund : Fund Q paint d f x j) :
    ∀ a, Caller r x a → (ship Q d f a).PickGap T q k ε := by
  obtain ⟨_, hn, h⟩ := (toll_small (d := d) G.bank.basic.eagle fund.valid).bound
  rcases fund with ⟨rfl, b⟩|⟨_, _, rfl, b, y⟩
  · exact fun _ c => (G.helm d .zero tim b c).prior T k he.le (fun _ => he.le)
  obtain ⟨_, _, N, yaw, rfl, rfl, bd⟩ := y.chip G.bank.basic.eagle (e.P.O.dim + 1) hn h he
  exact G.row raft tim T k he b yaw (Nat.lt_succ_self _) bd N

omit tim he in
lemma billed {a m c} (y : Speaking r x a m c) (p : Precise r x a)
    {j : ℝ} (fund : Fund Q paint d f x j) :
    ∃ w : Pane.Law, w.ok j ∧
      (ship Q d f a).film.View (Worth.mass Ω) w ∧
      ∀ k, w.ok k → w.B k = c / Q.W * rate e paint (r.here x) k := by
  have v := G.bank.basic.eagle
  have jp := (fund.broad v G.hue).pos
  obtain ⟨_, hi, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (fund.open_up v))
  obtain ⟨i, ji, ih⟩ := exists_rat_btwn (Set.mem_Ioi.mp hi)
  have fi : Fund Q paint d f x i := h ⟨ji, ih⟩
  have ip : 0 < i := by exact_mod_cast jp.trans ji
  obtain ⟨_, tim⟩ := (clock_valid v).timed ip
  obtain ⟨w, b, t⟩ := G.paid d fi.valid tim (fi.broad v G.hue) y p
    (fun T k _ he => G.horizon raft tim T k he fi _ ⟨⟨_, _, y⟩, p⟩)
  exact ⟨w, ⟨jp.le, ji.le.trans b.endpt.ge⟩, t, (fun k _ => b.fares k)⟩

end Grant
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
