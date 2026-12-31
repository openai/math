module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Cloth
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Night
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.Cafe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Piano

/-!
# Staffing an insertion at a point

Static geometric kit. An installation records the basin suppliers and date
(world/model, entrances, Frobenius iterate), and the phonograph records the
spooled song raster, before choosing any small errors. A separate API will
supply installation data along with guarantees about the two sides of the
pressure wedge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

open AG Crochet

def count : Set (l.setting Unit).D → ℝ :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.μ

/-- Model, date and basin suppliers. -/
structure Deck where
  D : Diadem (g s)
  k : Crown D
  b : ℕ
  iter : ℕ
  tree : D.A.Birch

variable {s}

abbrev Deck.album (t : Deck s) := t.tree.album t.k.epoch count

structure Deck.Ready (t : Deck s) : Prop where
  fit : t.D.Fits (z s)
  size : l.MeterSize t.b t.iter
  hush : Hush _ s.root t.b t.iter
  music : ∃ a, t.tree.Piano t.k.epoch count a
  voice : ∃ (X : t.D.Rig) (u : Album X.farm (M s) t.b),
    Motet t.k (dyed s X t.k) t.iter u

def Limits (s : Study l I) (L : ℝ) :=
  1 ≤ L ∧ ∀ k, L⁻¹ < x s k ∧ x s k < L


set_option backward.isDefEq.respectTransparency.types false in
structure Record (t : Deck s) where
  X : t.D.Rig
  u : Album X.farm (M s) t.b
  J : Type
  [ft : Fintype J]
  [lin : LinearOrder J]
  [top : OrderTop J]
  r : Wall.Ordnance.Riff X
  w : Bean X.Fingers (B s) J
  χ : Dye s
  song : J → (M s).Song t.b
  chart : (dyes s).Chart t.b
  η : ℝ
  K : ℝ
  L : ℝ

attribute [instance] Record.ft Record.lin Record.top

variable {t : Deck s}

abbrev Record.stripes (R : Record t) := fun a => chunk s R.X (R.χ a)

set_option backward.isDefEq.respectTransparency.types false in
structure Record.Ready (R : Record t) : Prop extends t.Ready where
  voiceReady : Motet t.k (dyed s R.X t.k) t.iter R.u
  goal : Goal s R.χ
  mem (i) : R.song i ∈ R.u.songs
  score : StrictAnti (R.chart.score ∘ R.song)
  pos : 0 < R.η
  delivers : R.u.Delivers R.song R.χ R.w R.η
  law : R.w.Law
  dim : R.w.F.r = ((g s).shape (g s).base).dim
  works : R.r.Works t.album R.w R.stripes (targetH s R.X)
  limits : Limits s R.L
  bound : 1 ≤ R.K
  transfer (f₀) : YearlyPies (Garland.Issues l R.chart t.iter R.L R.K f₀)

lemma Deck.Ready.play [Garland.TransferAPI] (h : t.Ready) :
    ∃ R : Record t, R.Ready := by
  obtain ⟨L, hL⟩ : ∃ L, Limits s L := by
    refine Filter.Eventually.exists (f := atTop) ?_
    have ev (k) : ∀ᶠ L in atTop, L⁻¹ < x s k ∧ x s k < L :=

      (tendsto_inv_atTop_zero.eventually (gt_mem_nhds (xpos s k))).and (eventually_gt_atTop _)
    exact (eventually_ge_atTop 1).and (eventually_all.mpr ev)
  obtain ⟨chart, hchart⟩ := Garland.TransferAPI.yearly h.size (good s)
  obtain ⟨K, hK, transfer⟩ := hchart L hL.1
  obtain ⟨_, pn⟩ := h.music
  obtain ⟨X,u,motet⟩ := h.voice
  obtain ⟨χ, hc⟩ := goal s
  obtain ⟨J,ft,lin,song,hits,ord,anti⟩ := motet.valid.spin chart.score
    (chart.strict.monotone.monotoneOn _) (chart.injective.injOn)
  obtain ⟨lace,hl⟩ := motet.valid.weave song χ hits ord hc.positive hc.cash
  obtain ⟨w, hw, dim, made⟩ := pn.perform hl.valid
  obtain ⟨r, works⟩ := made (width_valid s)
  obtain ⟨η, hpos, delivers⟩ := hl.delivers hw
  have : Nonempty J := by
    obtain ⟨z⟩ := touch s X t.k
    obtain ⟨i,-⟩ := hw.unit z
    exact ⟨i⟩
  let : OrderTop J := Fintype.toOrderTop J
  refine ⟨⟨X,u,J,r,w,χ,song,chart,η,K,L⟩, h, motet, hc, fun i =>
    hits ▸ Set.mem_range_self _, anti, hpos, delivers, hw.toLaw, dim, ?_, hL, hK, transfer⟩
  have horiz : lace.horiz = fun a => chunk s X (χ a) :=
    funext fun a => (hl.horiz a).trans (tally_eq motet _)
  rw [horiz] at works
  exact works

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
