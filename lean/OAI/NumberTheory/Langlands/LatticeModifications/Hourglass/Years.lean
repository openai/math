module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Store
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Alignment
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Spin

/-!
# Timing for the fastest comparison

Here we prove the asymptotic estimate `YearScan`, assuming `Scheme.Primed` and
the **one-tray** argument (`Crown`). See `Lens`, `Glass`,
`Store` for the interfaces; here we explain just this timing step.

At an index j we have, among other things, a draft with design parameters
and a tray specifying finite inventories (tokens and badges) and speed
comparisons. For each R, ε > 0 we need `Scan` eventually (along outer
ultrafilter U): in **every** eligible `Case` there are estimates such as rank
controlled by volume (original width on the color bounded by R;
ε error in normalized rank).
E.g., the rank on the cell with added belt of beads should still be
priced at the original word width.

We use nested filters (as for Easel's positive tests). By the epoch law
it suffices to have `Scan`, with data at j, eventually in i then
eventually in j for the inner ultrafilter `D.epoch.inn i`. Here are the
steps in this nested regime, with e = ε/16.

* First (`prepare`, outer i), we can arrange the quantitative parameters.
  Crucially we have moduli (`Tune`) fixed even before fixing i.
  The token inventory depends only on draft entry n, so for example
  the width ceiling (fan + 3 × token count + 1) does too.
  For ordinary bank tests we use `Job` with width allowance
  2 × (ceiling − 1) + 1. So its required count too depends only on n.
  But belt length is set to draft knob N (`(dials d).v`), eventually
  ≥ the requirement: N goes to infinity with n frozen, by
  the hierarchy of epochs for a valid design (`count_above`).
  Likewise the scale fan / N gets small enough for gate tests whose
  surplus threshold is mesh(n). And as in Easel, `wob`, for control
  of width drift, is so small that even token count × wob ≤ mesh(n).
  We can also align the volume function at i (used in the input
  estimates) to target volume: for widths in `[0,R]`, evaluating the
  former even within 16 × mesh(n) of the width gives error ≤ e.
  This uses continuity with compactness (`strip`) and mesh tending
  to zero.

* Next (`stock`, now local to i), we get `Store` on the fixed tray
  from i (with e as precision), using weave, rates and cost at j.
  The remaining estimates are largely direct applications of
  the hypotheses in `Primed.traces`: `Oracle` for ordinary-word
  estimates, `Soot.Yield` for fee and gate. We get the simultaneous
  estimates because only finitely many eventualities are needed here.
  E.g., for `Store.gate`, we only need cells and words on the badge
  inventory; we fix surplus threshold mesh(n) and use the ceiling
  above, so that we can allow grains of width ≤ fan / N; and the gate
  estimate already tests all eligible spigots, **inside** the
  eventuality.

* Now `Crown` gives us `Scan` on that fixed tray. This suffices
  (`on_tray`): we can assume the draft is unchanged from i to j, and
  ditto inventories and relevant speed comparisons, so any case
  eligible on j's tray is eligible on i's. Even the
  belt conditions only need speed comparisons within inventory,
  thanks to `Legible` at i.

Here we don't produce belts; `Sands.years` also passes through
`Rim` for the other parts of the contract.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Easel Supply Vacuum Dust Filter Finset
open scoped Topology

namespace SandEons

variable {I : Type} {U : UFrame I} {J : Design U} {S : Scheme}

lemma count_above (v : J.Valid) (f : ℕ → ℕ) :
    ∀ᶠ i in U.f, f (J.seq i).n ≤ (dials (J.seq i)).v.val := by
  obtain ⟨e, m, -, -, t⟩ := v.timing
  have h : (e 4).Frozen (fun i => (J.seq i).n) :=
    (t 0).1.mono (m (by decide))
  filter_upwards [fresh_above (h.comp f) (t 4).2] with i hi
  exact hi.le.trans (Nat.le_succ _)

lemma shrink (v : J.Valid) :
    Tendsto (fun i => (mesh (J.seq i).n : ℝ)) U.f (𝓝 0) := by
  simpa [mesh] using!
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp
      (factorial_tendsto_atTop.comp v.tendsto)).inv_tendsto_atTop

variable {vol : (Col → ℝ) → ℝ}

/-- Compact unary price alignment as in `Scheme.alignment`, here in an
absolute strip (so accommodates variation on *either* side). -/
lemma strip (V : Album)
    (k : ∀ x, 0 ≤ x → S.face.supports x → V.total S.face x = vol x)
    (R : ℝ) {e} (p : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ θ in 𝓝 V.center, ∀ x ∈ Set.Icc 0 R, ∀ y : ℝ,
      |y - x| < δ →
        |V.vol θ S.col.1 (ray S.face y) - vol (ray S.face x)| ≤ e := by
  let f (z : V.Θ × ℝ) := V.vol z.1 S.col.1 (ray S.face z.2)
  have fc : Continuous f := by
    refine (V.continuous _).comp (continuous_fst.prodMk (continuous_pi ?_))
    intro t
    change Continuous (fun z : V.Θ × ℝ => if t ∈ S.face then z.2 else 0)
    split
    · exact continuous_snd
    · exact continuous_const
  have h : ∀ᶠ z in 𝓝 (V.center, (0 : ℝ)), ∀ x ∈ Set.Icc 0 R,
      |f (z.1, x + z.2) - f (V.center, x)| < e := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    exact ((fc.comp (continuous_fst.fst.prodMk (continuous_snd.add continuous_fst.snd))).sub
      (fc.comp (continuous_const.prodMk continuous_snd))).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using p))
  rw [nhds_prod_eq] at h
  obtain ⟨P, hP, Q, hQ, h⟩ := mem_prod_iff.mp h
  obtain ⟨δ, hδ, b⟩ := Metric.mem_nhds_iff.mp hQ
  refine ⟨_, hδ, ?_⟩
  filter_upwards [hP] with θ hθ x hx y d
  have mem : y - x ∈ Q := b (by simpa [Metric.mem_ball, Real.dist_eq] using d)
  have hy : |f (θ, x + (y - x)) - f (V.center, x)| < e :=
    @h (θ, y - x) ⟨hθ, mem⟩ x hx
  rw [← Scheme.adjust V k hx.1, ← show x + (y - x) = y by ring]
  exact hy.le

variable {d : Draft} {T : Tray} {R e : ℝ} {D : Deck U} {t : Tempo U}

lemma mesh_real (n : ℕ) : 0 < (mesh n : ℝ) :=
  Rat.cast_pos.mpr (mesh_pos n)

def task (S : Scheme) (A : Tokens) (t₀ : Tune) (pe : 0 < e) : Job :=
  ⟨S.roof A, e, 1, t₀, S.roof_pos A, pe, one_pos⟩

def scalar (S : Scheme) (u : ℕ → (Col → ℝ) → ℝ) (x : ℝ) :=
  u S.col.1 (ray S.face x)

/-- Quantitative data to arrange in outer i in preparation for working
with inner j. -/
structure EpochData (S : Scheme) (d : Draft) (T : Tray) (R : ℝ)
    (vol : (Col → ℝ) → ℝ) (v : ℝ → ℝ) (t₀ t₁ : Tune) (pe : 0 < e) : Prop where
  legible : S.Legible d T
  small : (dials d).wob ≤ mesh d.n
  drift : T.kit.tokens.card * (dials d).wob ≤ mesh d.n
  agree {x y : ℝ} : 0 ≤ x → x ≤ R → |y - x| ≤ 16 * mesh d.n →
    |v y - vol (ray S.face x)| ≤ e
  count : (task S T.kit.tokens t₀ pe).count ≤ (dials d).v.val
  grain : S.fan.val * crumb d 1 ≤
    min (ceiling S T) (t₁.grain (ceiling S T) e (mesh d.n))

lemma prepare (h : S.Choir D t) (V : Album)
    (k : ∀ x, 0 ≤ x → S.face.supports x → V.total S.face x = vol x)
    {θ : I → V.Θ} (hθ : Tendsto θ U.f (𝓝 V.center))
    (R : ℝ) (t₀ t₁ : Tune) (pe : 0 < e) :
    ∀ᶠ i in U.f, EpochData S (t.design.seq i) (D.tray i) R vol
      (scalar S (V.vol (θ i))) t₀ t₁ pe := by
  have v := h.valid_tempo.design
  have count := count_above v (fun n => (task S (lots D n) t₀ pe).count)
  have grain := diagonal v 1
    (fun n _ _ z =>
      let b := S.roof (lots D n) + 1
      S.fan.val * z ≤ min b (t₁.grain b e (mesh n)))
    (fun n _ => ⟨1, one_pos, fun _ _ _ => by
      have bp := add_pos (S.roof_pos (lots D n)) one_pos
      have m := lt_min bp (t₁.pos _ _ _ bp pe (mesh_real n)).1
      exact ⟨_, div_pos m (by positivity),
        fun _ hz => (le_div_iff₀' (by positivity)).mp hz⟩⟩)
  obtain ⟨δ, hδ, band⟩ := strip V k R pe
  have hδ' : (16 : ℝ) * 0 < δ := by simpa using hδ
  filter_upwards [count, grain, hθ.eventually band,
      ((shrink v).const_mul 16).eventually (gt_mem_nhds hδ'),
      h.legible, wob_small v _ mesh_real, h.lot_wob _ mesh_real]
    with i count grain band mem leg sm dr
  rw [← h.inventory i] at count grain
  refine ⟨leg, ?_, ?_, fun x X y => band _ ⟨x, X⟩ _ (lt_of_le_of_lt y mem), count, grain⟩
  · exact_mod_cast sm.le
  · exact_mod_cast dr.le

variable {r : I → RateCard}

lemma gap (h : T.Prices U r) (pe : 0 < e) (a : ℝ) :
    ∀ᶠ i in U.f, ∀ x ∈ T.badges, ∀ y ∈ T.badges, x.slot = y.slot → T.slower x y →
      a * (r i).rate x ≤ e * (r i).rate y := by
  simp only [eventually_all_finset, eventually_all]
  intro x hx y hy s l
  have b := (h x hx y hy s l).const_mul a
  rw [mul_zero] at b
  filter_upwards [b.eventually (gt_mem_nhds pe)] with i k
  rw [← div_le_iff₀ ((r i).pos y), mul_div_assoc]
  exact k.le

variable {N : I → Ac.{0}} [∀ i, Tensor (N i)]
  {w₀ w : ∀ i, Weave (N i) Badge} {c : ∀ i, Cost (N i)}
  {t₀ t₁ : Tune} {u : ℕ → (Col → ℝ) → ℝ}

lemma grosses (h : Oracle U (T.shelf S.face) t₀ r c w₀ u) (pe : 0 < e) :
    ∀ᶠ i in U.f, ∀ X ∈ T.badges.powerset, S.Stroke X →
      |(c i).rank ((w₀ i).b.v X) / (r i).unit X - scalar S u (S.width X)| ≤ e := by
  simp only [eventually_all_finset, eventually_all]
  intro X hx st
  have t := h.core.rank (st.unary (mem_powerset.mp hx))
  rw [st.width_eq] at t
  filter_upwards [Metric.tendsto_nhds.mp t e pe] with i m
  rw [Real.dist_eq] at m
  exact m.le

/-- We apply this at a fixed outer index, using its tray (here U will be
the local inner ultrafilter). E.g., we can combine the gate estimates since
all cells that fit are among a *finite* collection. -/
lemma stock (pe : 0 < e)
    (g : EpochData S d T R vol (scalar S u) t₀ t₁ pe)
    (h : Oracle U (T.shelf S.face) t₀ r c w₀ u)
    (y : Soot.Yield U (T.shelf S.face) t₁ r c w S.arity u)
    (m : ∀ᶠ i in U.f, (w₀ i).b = (w i).b)
    (s : ∀ᶠ i in U.f, Installation T.badges (c i) (w i)) :
    ∀ᶠ i in U.f, Store S d T R (w i) (r i) (c i) vol e (scalar S u) := by
  classical
  let words := T.badges.powerset
  let cells := (words ×ˢ words.powerset).image (fun x => Cell.mk x.1 x.2)
  have cf {z} (fz : Cell.Fits z T.badges) : z ∈ cells := mem_image.mpr
    ⟨(z.A, z.G), mem_product.mpr ⟨mem_powerset.mpr fz.sub, mem_powerset.mpr fz.grains⟩, rfl⟩
  have fees : ∀ᶠ i in U.f, ∀ z ∈ cells, Toll S T z →
      ((w i).cell z).null (c i) / (r i).unit z.A ≤ scalar S u (net S z) + e := by
    simp only [eventually_all_finset, eventually_all]
    intro z _ toll
    exact y.fee (fun _ _ => rfl) toll _ pe
  have gates : ∀ᶠ i in U.f, ∀ X ∈ words, ∀ z ∈ cells, Toll S T z →
      (T.shelf S.face).Unary S.col.1 X →
      (T.shelf S.face).Appends S.face z X →
      (S.width z.A : ℝ) ≤ ceiling S T → UpTo (ceiling S T) X →
      (mesh d.n : ℝ) ≤ net S z →
      (∀ Y ∈ z.G, S.tune.width Y ≤ S.fan.val * crumb d 1) →
      ∀ p : Spigot ((w i).v z), p.Rotor (c i).rank →
        (c i).loss ((w i).gate X z p) ≤ e * (r i).unit X := by
    simp only [eventually_all_finset, eventually_all]
    intro X _ z _ toll unary app b b' mn gr
    exact y.gate _ _ _ (add_pos (S.roof_pos _) one_pos) pe (mesh_real _)
      _ _ _ _ _ _ (fun _ _ => rfl) toll unary app b b' mn
      (fun Y hy => (gr Y hy).trans g.grain)
  have prices : T.Prices U r := fun _ hx _ hy => h.core.speed hx hy
  let j := task S T.kit.tokens t₀ pe
  have lift {X} (hx : UpTo (ceiling S T) X) : UpTo j.L X :=
    fun x => (hx x).trans (add_le_add_left j.small _)
  filter_upwards [m, s, prices.sorted, gap prices pe (dials d).v.val, grosses h pe,
      fees, gates, Scheme.spin j h.joint, swivel j h.joint]
    with i m s sorted gp gr fee gate spin swivel
  rw [m] at gr spin swivel
  exact {
    legible := g.legible
    small := g.small
    drift := g.drift
    agree := g.agree
    installation := s
    sorted := sorted
    gap := fun hx hy => gp _ hx _ hy
    rank := fun st hx => gr _ (mem_powerset.mpr hx) st
    fee := fun fz => fee _ (cf fz)
    gate := fun fz toll unary =>
      gate _ (mem_powerset.mpr unary.sub) _ (cf fz) toll unary
    single := fun x y dis l b => spin.free x y dis l (lift b)
    bank := fun n b u r =>
      swivel.bank (g.count.trans n.ge) _ _ _ b (lift u) _ (.inl ⟨rfl, r⟩)
  }

lemma on_tray {T' : Tray} {b : Belt} {β χ : Badge} {A M : Tokens}
    (leg : S.Legible d T) (s : T.Sync T') (k : Case S d T' R b β χ A M) :
    Case S d T R b β χ A M := by
  have word : A ∪ M ⊆ T.kit.tokens := by rw [s.tokens]; exact k.word
  have part : A ⊆ T.kit.tokens := subset_union_left.trans word
  have first {X z} (w : X ⊆ T.kit.tokens) (f : First T' (S.base d X) z) :
      First T (S.base d X) z :=
    ⟨f.mem, fun x hx n =>
      (s.lags (leg.base w hx) (leg.base w f.mem)).mpr (f.wins x hx n)⟩
  have hb := leg.base part k.original.mem
  have act : actual S d T = actual S d T' := by unfold actual; rw [s.tokens]
  have mem (j) : b.bead j ∈ T.badges := by rw [s.badges]; exact k.belt.mem j
  refine { k with word, original := first part k.original,
                  combined := first word k.combined, belt := ?_ }
  refine { k.belt with
    mem := mem
    fresh := by rw [act]; exact k.belt.fresh
    below := fun j => (s.lags (mem j) hb).mpr (k.belt.below j)
    above := ?_ }
  intro j x hx lt
  have badge : x ∈ T.badges := by
    obtain ⟨_, t, h⟩ := mem_biUnion.mp hx
    exact leg.brush t h
  rw [act] at hx
  exact (s.lags badge (mem j)).mpr
    (k.belt.above j x hx ((s.lags badge hb).mp lt))

lemma scan [Crown] (h : S.Primed D t r c w vol) : YearScan S D t r c w vol := by
  intro R ε _ pε
  have pe : 0 < ε / 16 := by positivity
  obtain ⟨w₀, V, θ, t₀, t₁, m, k, hθ, hy⟩ := h.traces
  have ch := h.choir
  have data := prepare ch V k hθ R t₀ t₁ pe
  have frozen : D.epoch.Frozen t.design.seq := by
    obtain ⟨a, h⟩ := ch.nonempty
    exact ch.tempo a h ▸ ch.valid.design_frozen h
  apply D.epoch.eventually_iff.mpr
  filter_upwards [data, hy, D.epoch.eventually_iff.mp m, D.epoch.eventually_iff.mp h.stock,
      ch.valid.sync, frozen]
    with i g hy m st sy fr
  have stores := stock pe g hy.1 hy.2 m (by
    filter_upwards [st, sy] with j st sy
    rwa [sy.badges])
  filter_upwards [stores, sy, fr] with j store sy fr
  rw [fr]
  exact fun _ _ _ _ _ case => Crown.scan pε store (on_tray g.legible sy case)

end SandEons

public theorem Sands.years [Rim] [Crown] : Sands where
  scan := SandEons.scan

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
