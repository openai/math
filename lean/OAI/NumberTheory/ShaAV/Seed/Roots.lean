module

public import OAI.NumberTheory.ShaAV.Seed.GlobalTuple
public import OAI.NumberTheory.ShaAV.Seed.Prelim
public import OAI.NumberTheory.ShaAV.Mark.API
public import OAI.NumberTheory.ShaAV.Seed.Inner.Majority
import OAI.NumberTheory.ShaAV.Seed.Ram.Sampling
import OAI.NumberTheory.ShaFiniteness.Pad.Transport

/-!
# Producing the marked root

We use local targets at p for the prescribed marks and for unramifiedness.
Simultaneously we force a majority orbit using a target at an auxiliary
fixed prime q. Rounding globally at the stated budget is possible thanks
to the spanning hypothesis. Finally we apply the arithmetic complete
intersection bounds and sample via the majority orbit.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Real
open OAI.NumberTheory.ShaFiniteness.Seed (Often)

variable {X : AV} {u : ParamV} {p : Nat.Primes} {m : ℕ} {ι : Type}
variable {F K : Amb} {d : X.Defined F} {z : Pad p → ι → X}

lemma Marks.size' [Fintype ι] (hz : Marks u K m z) {c : ℕ} (hc : c ≤ u.Y) :
    (Fintype.card ι ≤ 1 ∧ m + c ≤ ell u) ∨ (Fintype.card ι ≤ 2 ∧ (m+1)*c ≤ ell u) := by
  rcases hz.size with h|h
  · exact .inl ⟨h.1, (Nat.add_le_add_left hc m).trans h.2⟩
  · right; rw [Nat.mul_comm]; exact ⟨h.1, (Nat.mul_le_mul_right _ hc).trans h.2⟩

variable [NNData] [NumberField F] [NumberField K]
variable {C R : ℝ} {f : Fin X.g → X → ℂ} {x : X}

lemma unram [Pads] (hFK : F ≤ K) (hun : Unram K p)
    (rep : Report d K u C R f)
    (s : ∀ e, IsRep K e → Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f)
    (hx : x ∈ zeros f) [NumberField ((X.auto d).field K x)] :
    Unram ((X.auto d).field K x) p := by
  apply Action.unram_of_rep _ hFK (rep.smooth hx) hun
  intro e he y hy g hg
  have hym := rep.orbit hx hy
  have hf := Pads.unram_iff_inertia.mp hun e g.val hg
  have hgy : (X.auto d).act g y ∈ zeros f := rep.orbit hym ⟨g, hf, rfl⟩
  exact (s e he).fixed (sup_le ((le_alg K).trans (alg_le_padAlg e)) (padQ_le e)) y hym
    ((rep.rat hym).mono (alg_le_padAlg e)) _ hg (hf.sup (fixes_padQ_of_inertia hg)) hgy

lemma Majority.often [Fintype ι] (maj : Majority d K u f x)
    (hFK : F ≤ K) (hz : Marks u K m z)
    (rep : Report d K u C R f)
    (s : ∀ e, IsRep K e → Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f)
    (hx : x ∈ zeros f) [NumberField ((X.auto d).field K x)]
    {r : ℝ} (hr : 0 ≤ r)
    (hb : (r + loss u) * (ell u : ℝ)^X.g ≤ (m : ℝ)^X.g) (i : ι) :
    Often ((X.auto d).field K x) r (fun e : Pad p => X.chord (.fin e) x (z e i) < 1) := by
  apply Action.often _ hFK (rep.smooth hx) (fun e y => X.chord (.fin e) y (z e i) < 1)
  · intro e e' g hf he y hy
    have top (x : X) : X.Rat ⊤ x := fun _ => trivial
    change X.chord _ (X.act _ y) _ < 1
    rw [← hz.cov _ hf e e' he i, (d g.property).chord_act]
    refine lt_of_eq_of_lt ?_ hy
    exact (top y).chord_eq (top _) (fun a _ => he a)
  · intro e he
    exact maj.mark rep hx _ ((s e he).count i).symm.le hr hb

variable [Pads] [Inner.MajorityKit] [Mark.Target] [Volume.Theory]
variable [MetricKit] [X.Algebraic] [X.Standard]

theorem roots (hg : 0 < X.g) (d : X.Defined F) (S : Finset Nat.Primes) :
    ∀ᶠ u in largeV X.g, Roots d S u := by
  obtain ⟨q, c, -, majority⟩ := (Inner.MajorityKit.often X hg).exists
  obtain ⟨c', mark⟩ := Mark.Target.target X hg
  obtain ⟨C, lo, bound⟩ := Volume.Theory.exists_bound X
  filter_upwards [eventual_real X.g (log q.val), eventual_nat X.g c, eventual_nat X.g c',
    eventual_real X.g C, eventual_nat X.g X.e, eventual_nat X.g (Fintype.card X.ι),
    eventually_small_primes X.g S, ParamV.eventually_dim]
    with u hq hc hc' hi he size hs hd
  intro p hp hp' K nK hFK budget m ι fin non z hz R hR hR' span r hr hb
  have defn := d.mono hFK
  have pq : p ≠ q := by
    rintro rfl
    exact (hp.trans hq).not_gt (by money only)
  -- Local targets.
  choose a am ac ab ha using fun e => mark m (ell u) hz.pos ι (hz.size' hc') p
    (p_larger hp hc').le e (K ⊔ padQ e) (defn.mono le_sup_left) (z e) (hz.rat e) (hz.sep e)
  choose b bm bc bb maj using fun e =>
    majority K defn e (ell u) (hc.trans (by money only))
  have ta (e) (i) : X.Target 1 (ell u) X.act K e (a e i) :=
    ⟨by simpa using am e i, ac e i, ab e i⟩
  have tb (e) (i) : X.Target 1 (ell u) X.act K e (b e i) :=
    ⟨bm e i, fun _ h => bc e i _ (h.mono le_sup_left), bb e i⟩
  -- Global tuple with the resulting properties.
  obtain ⟨f, hf, fa, fa', fb⟩ :=
    global_tuple defn size hp' hq (start_cost budget) hR span pq ta tb
  have s (e) (h : IsRep K e) : Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f :=
    ha e f (fun i => by simpa using (hf i).mem) (fa e h)
      (fun i j x => fa' e h i x j)
  obtain ⟨v, hv, -⟩ := exists_rep K (Classical.ofNonempty : Pad q)
  obtain ⟨x, hx, deg⟩ := maj v f (fun i => (hf i).mem) (fb v hv)
  -- Harvest arithmetic and sampling estimates.
  obtain ⟨w, hw, -⟩ := exists_rep K (Classical.ofNonempty : Pad p)
  have rep := to_report d hFK bound hR span hf (s w hw).transverse
  have majx := majority_of_degree hFK hd rep hx hc deg
  have ht := majx.height rep hx lo hi hR
  have nf := (rep.smooth hx).numberField_field K
  have le := (X.auto d).le_field K x
  exact ⟨_, nf, x, le,
    (X.auto_defined_of_le d (hFK.trans le)).mp ((rep.smooth hx).defined_field _),
    root_budget hFK hd he hs budget rep hx lo hi hR hR' ht (unram hFK budget.unram rep s hx),
    ht, majx.often hFK hz rep s hx hr hb⟩

end SAV.Approx
