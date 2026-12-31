module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Course
public import OAI.NumberTheory.Langlands.WeightMonodromy.Helpers
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Scope.Bridge
import OAI.NumberTheory.Langlands.PhaseData.ContactLE
import OAI.NumberTheory.Langlands.Layout.Stitch.StitchOps
import OAI.NumberTheory.Langlands.WeightSum

/-!
# From sparse incidence to the hull
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

open Voyage Real
open GField Incidence Restr

variable {K : GField} {r : Request K K}
variable {C : Ac.{0}} [Abel C] [Measured C] {d : Diagram C r.V r.A K.G} {v : r.V}
variable {b : Base} {s : FieldAt b} {P : Plan s} {t : ℕ} {H M : ℝ}

/-- Background sky available for both scales. -/
structure Climate (r : Request K K) (d : Diagram C r.V r.A K.G) (v : r.V) : Prop where
  valid : d.Valid r.world
  wild : (d.loc v).Wild r.world v (r.place v).phaseData (r.world.n v)

def Climate.sky [Sparse.PackingAPI] (c : Climate r d v) :
    Sky C r.V r.A (r.place v).phaseData where
  W := r.world
  v := v
  loc := d.loc v
  n := r.world.n v
  base := c.valid.sheetBase c.wild
  full := ⟨r.base v, r.top v, r.base_le_top v⟩
  one := (mul_comm ..).trans (r.mul_sub v)
  packed := Sparse.PackingAPI.packsAll (c.valid.sheetBase c.wild)

lemma Climate.tall [Sparse.PackingAPI] (c : Climate r d v) : 1 ≤ c.sky.full.size := by
  change 1 ≤ r.top v - r.base v
  rw [r.top_sub]
  exact one_le_inv₀ v.val.toPlace.weight_pos |>.mpr v.val.toPlace.weight_le_one

/-- Arithmetic station inputs throughout a scale. -/
structure Ready (r : Request K K) (d : Diagram C r.V r.A K.G) (v : r.V)
    (P : Plan s) (t : ℕ) (H M : ℝ) : Prop where
  p : Scope (r.place v) P t H M
  valid : b.Valid
  low : Sparse.lowOrder b.K ≤ T t
  service : ∃ bad, b.excl ⊆ bad ∧ Sparse.Service r d (T t) bad v

theorem Ready.hull [Sparse.PackingAPI] (Rdy : Ready r d v P t H M) (c : Climate r d v)
    {floor : ℝ} (deep : floor ≤ -T t)
    (x : r.A → ℝ) (hx : width x = H) :
    ∃ h : Hull c.sky (c.sky.station H x) (Rdy.p.course deep), ∀ l,
      Sparse.Basin r d v x (T t) M s.le Rdy.p.le (P.low l) (h.low l) := by
  let p := Rdy.p
  let z := c.sky.station H x
  have ok : z.Ok r.world v := ⟨p.scale.pos.le, hx, rfl⟩
  obtain ⟨bad, excl, service⟩ := Rdy.service
  have works (e : Entry b t) :
      Sparse.Works r d bad v (T t) M s.le p.le z (p.z.mesh e) :=
    service s.le p.le Rdy.low
      (p.field.log_rd.trans (p.scale.t_sq.trans p.scale.r_le)) ok p.scale.size
      (p.z.sheet e) (p.z.fits e p.scale)
      ((p.z.contact e).mono (p.scale.L_le.trans p.scale.r_le)) (p.saturates e)
  obtain ⟨e⟩ := p.scale.entry_exists
  choose low basin using fun l => (works e).low (P.low l)
  refine ⟨{
    ok := ok
    eqH := rfl
    thick := p.scale.thick_one.trans c.tall
    low := low
    ε := H / T t
    small := p.scale.small
    defect := ?_
    stitch := ?_
    budget := ?_
    cells h _ l := (works (p.entry h)).cells (basin l)
    age h _ l _ ht := (works (p.entry h)).age (basin l) ht
    aux := ?_
  }, basin⟩
  · intro l
    apply (basin l).defect.trans
    have hw : width z.x = H := hx
    rw [hw]
    exact div_le_div_of_nonneg_left p.scale.pos.le p.scale.T_pos
      (le_self_pow₀ p.scale.T_one (by decide))
  · intro l h₀
    let h : P.High := h₀
    have st := (works (p.entry h)).stitch (basin l) (p.groups h) ∅
    rw [Sparse.fee_empty] at st
    exact st.imp (by rintro a _ ⟨i, rfl, he⟩; exact p.edge excl l h a i he)
  · intro h hc
    change (Fintype.card (Fin (p.entry h).n) : ℝ) * _ * _ ≤ _
    rw [Fintype.card_fin, p.mesh_count hc]
    exact p.scale.budget
  · intro h hc
    obtain ⟨f, hf⟩ := p.z.aux (p.entry h) Rdy.valid (p.valid.critical_side h hc).2
    exact ⟨p.z.chart f, hf, fun l _ ht => (works f).age (basin l) ht⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
