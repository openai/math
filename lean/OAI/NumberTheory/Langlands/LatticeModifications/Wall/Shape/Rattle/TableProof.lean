module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Cater
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Ate
import OAI.NumberTheory.Langlands.AG.ECy.ClipPush

/-!
# Itemizing

Given calibration on rigs (`Listed`), the Bonfire exchange computes the
degree directly on Basin, for every price satisfying the rule (and giving
existence, via the Recipe price `cream`). Projection of measurements here
uses `Ration` at no clipping.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open _root_.CategoryTheory Filter AG Space PressureRoots

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}

set_option backward.isDefEq.respectTransparency.types false in
private lemma both {f : r.Flame A} {l l' : ℕ} {p : r.Roll A f.M B l l'}
    {u : S.Panel → ℝ} {v : r.dst.Panel → ℝ} {L} (q : p.Quote u v L)
    (el : (1 : ℕ∞) ≤ l) (er : (1 : ℕ∞) ≤ l') :
    EPicR.pull p.berth L =
      EPicR.pull p.left (EPicR.pull (S.forgetMap el) (S.widthPrice u)) +
      EPicR.pull p.right (EPicR.pull (r.dst.forgetMap er) (r.dst.widthPrice v)) := by
  refine q.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [p.spool.special.hrz_eq el, p.spool.special.pull_low, Roll.left, EPicR.pull_comp]
    rfl
  · rw [Special.hrz_eq _ er, Special.pull_low, Roll.right, EPicR.pull_comp]
    rfl

/-- In particular: the rule holds for the recipe price. -/
public lemma Roll.Wake.price_cream
    [Nonempty r.Hot]
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
    [ChernAPI R.k] [ChainOrientation R.p R.k R.n R.E]
    {f : r.Flame A} {m l l' : ℕ} {p : r.Roll A f.M B l l'}
    {k : S.Fits m l} {k' : r.dst.Fits m l'}
    (w : p.Wake f.stamp k k')
    {u : S.Panel → ℝ} {v : r.dst.Panel → ℝ}
    (fair : p.Fair f) (d : Recipe r) :
    w.Price u v (d.cream k (u,v)) :=
  both (w.quote_cream fair d) _ _

private lemma soon (S : Shape R) (m : ℕ) (h : 0 < m) :
    ∀ᶠ l : ℕ in atTop, S.Fits m l := by
  filter_upwards [eventually_ge_atTop (m + S.buffer)] with l hl
  exact ⟨Nat.cast_pos.mpr h, by change (m : ℕ∞) + S.buffer ≤ _; exact_mod_cast hl⟩

variable
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [Crossing R.p R.k R.n R.E] [ChernAPI R.k]
  [ECyAPI R.k] [ChartDimAPI R.k] [CateringAPI r] [FlashAPI R]
  {o : r.Spark A} {b : r.Bonfire o}
  {u : S.Panel → ℝ} {v : r.dst.Panel → ℝ} {V : ℝ} {ν : A.D.Trace}
  {col : ∀ X : A.Rig, b.f.On X.cell → Column X}

private lemma oneLevel (h : b.Listed u v V ν col) {m l l' : ℕ} [NeZero l]
    {p : r.Roll A b.f.M B l l'} (fair : p.Fair b.f) (sock : S.Socket l)
    (k : S.Fits m l) (k' : r.dst.Fits m l') :
    p.Itemized b.f u v V ν col k k' := by
  have := h.hot
  have flash := fair.flash b.ship k k'
  have := CateringAPI.toast (r := r)
  have ration := fun w => ToastAPI.ration w (flash.lens w) sock
  have engr := h.engraving p k k' fair
  obtain ⟨w⟩ := flash.wave.wakes
  obtain ⟨pa, pb, dim, stage, port, z, hz, _⟩ := ration w
  have := pa.good
  obtain ⟨d⟩ := CateringAPI.recipe (r := r) h.rankOne
  have pull (X : A.Rig) hx (hi : l ≤ X.O.level) (a : X.M.Map p.spool) (ha : a.layer.e = 1)
      (w : p.Wake b.f.stamp k k') L (price : w.Price u v L) :
      EPicR.pull (w.traceMap a) L = (col X hx).L := by
    have q := w.quote_cream (u := u) (v := v) fair d
    rw [Roll.Wake.traceMap, EPicR.pull_comp]
    exact (engr X hx hi).line a ha _ (price.trans ((both q _ _).symm.trans q))
  exact {
    flash := flash
    wakes := ⟨w⟩
    engraving := engr
    equivariant X hx hi := by
      obtain ⟨a, ha, e⟩ := hx.spool p.one_le hi
      exact ⟨a, by rw [ha]; rfl, ha, e⟩
    cart := (r.rod k).cart
    over _ := rfl
    cover := p.arch.gate_surj
    both := ⟨_, fun w => w.price_cream fair d⟩
    pull := pull
    PQP := pb
    good := pa.good
    cycle := ⟨z, hz, fun _ h' => ECy.eval_id_injective pb (h'.trans hz.symm)⟩
    ticket _ := ⟨stage, dim, by rw [List.length_replicate], by simp [port]⟩
    basin X hx hi w L price CY hcy := by
      have g := engr X hx hi
      obtain ⟨a, ha⟩ := g.over
      obtain ⟨_, _, _, _, _, z', hz', tar⟩ := ration w
      obtain rfl : CY = z' := ECy.eval_id_injective pb (hcy.trans hz'.symm)
      have eq := tar a ha g.valid X.r h.balance (List.replicate S.dim L) (by simp)
        Set.univ Set.univ (fun _ _ _ => Iff.rfl)
      have full : ECy.clip Set.univ X.M.surge = X.M.surge := ECy.clip_univ
        g.valid.fertile.stage.charted g.valid.fertile.spdim _
      rw [full, ECy.clip_univ stage.charted dim, List.map_replicate] at eq
      rw [g.degree, ← pull X hx hi a ha w L price]
      exact congrArg (fun x => (col X hx).σ * (x / S.dim.factorial)) eq
    ration := ration }

public theorem itemize [ScreenAPI R] (speed : b.f.Speed) (h : b.Listed u v V ν col) :
    b.Itemized u v V ν col where
  accepted := b.accept
  speed := speed
  high := b.ok.valid.toValid.rig h.body
  casting := r.match_castOrd A
  computation m hm := by
    have := CateringAPI.toast (r := r)
    filter_upwards [eventually_ge_atTop 1, soon _ m hm] with l' hl' k'
    filter_upwards [eventually_ge_atTop (l'+3), eventually_ge_atTop (R.n+3),
      soon _ m hm, ToastAPI.sockets (r := r)] with l lag hi k sock
    have : NeZero l := ⟨by omega⟩
    exact ⟨this, hl', lag, k, k', fun _ => ⟨fun ab => b.fair ab hl' lag hi,
      fun _ fair => oneLevel h fair sock k k'⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
