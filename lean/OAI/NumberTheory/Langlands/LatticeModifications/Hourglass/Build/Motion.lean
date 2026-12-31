module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Charger
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build.Uniform
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Glass
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build.Spin
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Edge

/-!
# Ticks at the literal destination

On a sewing certificate, all chart ingredients are available. The
rich belts are furnished by the full choir; the stamp is a marker
on the actual destination and the scale seam tells us its unit
equals the hardware rate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build

open Supply Vacuum PIT Easel Dust Patchwork Emission Filter

set_option autoImplicit false

variable {I : Type} {U : UFrame I} {p : Mount U}

open scoped Topology in
lemma mesh_le (v : p.Valid) {δ : ℚ} (pos : 0 < δ) :
    ∀ᶠ i in U.f, 8 * mesh (p.draft i).n ≤ δ := by
  have hn : Tendsto (fun i => (p.draft i).n.factorial) U.f atTop :=
    tendsto_atTop_mono (fun _ => Nat.self_le_factorial _) v.tempo.design.tendsto
  have hm : Tendsto (fun i => mesh (p.draft i).n) U.f (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  exact (hm.const_mul 8).eventually (ge_mem_nhds (by rwa [mul_zero]))

lemma lit (p : Mount U) (i : I) :
    Lit p.scheme (({p.c} : Deck U).kit i).tokens := by
  intro t ht
  obtain ⟨b, hb, h⟩ := Tray.tokens_iff.mp ht
  simp [Deck.tray] at hb
  subst b
  rw [h.name]
  exact p.tone_c

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {m n k : T.Records} {r : I → RateCard} {w : Fibres x}
  {vol : (Col → ℝ) → ℝ}

lemma edge_ticks [Sands] (h : p.Stitch x m n r w vol)
    (e : p.Edge x m n r w vol {p.c} k) :
    let y := (p.sew x m w).y
    Ticks (k.station U p.F) (y.viewer k) (y.scenery.stamp k p.F) (hardware p r) := by
  intro y
  let z := y.scenery.stamp k p.F
  let s := k.station U p.F
  have fin : z.Final s := e.short_day.scenery.final e.short_day.decks
  refine ⟨fun i => Scheme.base_mono .., fin, ?_⟩
  intro Y β front δ R pos le
  obtain ⟨cap, hc⟩ := Spin.cap_exists h.primed.continuous R
  refine ⟨cap, fun ε hε => ?_⟩
  have scan := Sands.scan h.primed R ε (Rat.cast_pos.mpr (pos.trans_le le)) hε
  have choir := h.primed.choir
  filter_upwards [
    h.spigot, h.primed.stock, e.valid, e.gear, e.seam.decks.kit, e.seam.factors,
    Rim.rich choir, choir.legible, mesh_le h.valid pos, scan,
    fin.1.allowed.valid, fin.1.mark, fin.2 _ front.allowed front.spare,
    front.allowed.valid, front.first]
    with i supply stock valid gear kit fac rich leg mesh scan' mark shape before word first
  let M := y.machine k
  let j : Spin M i := ⟨p.scheme, p.draft i, p.all.tray i, k.kit i, r i, w i, vol,
    Y i, β i, z.mark i, Term (hardware p r) s Y β z i δ R⟩
  change j.K = _ at kit
  have ready : j.Ready δ R := by
    refine ⟨leg, rich, ?_, ?_, mesh, shape.1.1, mark, word, before,
      ⟨first.1, first.2⟩, ?_⟩
    · rw [kit]
      exact lit p i
    · rw [kit]
      exact Deck.kit_mono choir.valid e.seam.sub i
    · intro P g
      change Term .. at g
      exact ⟨g.sub, g.disjoint, g.before, g.behind, g.bound⟩
  change M.R i = _ at gear
  have auth : (M.R i).On j.K.tokens ∧
      Book.Agrees j.K.tokens (M.R i).book (j.S.book j.d j.w) := by
    rw [gear]
    exact Book.grade_spec valid
  have pay : s.unit z.mark i = (j.S.scale j.d j.r).unit j.m :=
    Finset.prod_congr rfl fun t ht => fac t (mark ht) (Mount.mark ht)
  dsimp only [s,z] at pay
  rw [pay]
  exact ready.run pos hc hε (e.short_day.lamp i) supply stock.valid auth.1 auth.2 scan'

public theorem ticks [Sands] {z : p.Route x m}
    (h : p.Stitch x m n r w vol) (good : Weal z n r w vol) :
    Ticks (z.dst.station U p.F) (z.y.viewer z.dst)
      (z.y.scenery.stamp z.dst p.F) (hardware p r) := by
  rw [good.years]
  exact edge_ticks h good.dst

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build
