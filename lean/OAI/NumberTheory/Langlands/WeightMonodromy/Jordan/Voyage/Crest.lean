module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Mast
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Deficit
import OAI.NumberTheory.Langlands.WinBasic

/-!
# Crests and gusts

Tilted subobjects for single pieces ("crests"). At critical sides these satisfy
the required sandwich; corresponding crests agree up to the ordinary depth cut.
Gust generators: slot ranges intersected with the corresponding crest, generating
it over an earlier crest.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

open Sparse Restr Incidence Real
open scoped Ac

variable {V A G : Type} {P : PhaseData G}
variable {C : Ac.{0}} [Abel C] [Measured C]
variable [Fintype A] {s : Sky C V A P} {b b' : Board} {h : b.High} {h' : b'.High}

theorem Sky.tame_pos (s : Sky C V A P) : 0 < P.L / P.e :=
  div_pos ((by norm_num : (0 : ℝ) < 1/2).trans_le s.base.phase.L_bound)
    (Nat.cast_pos.mpr s.base.phase.e_pos)

theorem Sky.valid (s : Sky C V A P) (m : Chart P) (j) :
    (m.stack j).Valid P s.W.span :=
  ⟨m.sheet.partition.pos _, (m.sheet.fine _).trans s.base.span,
    PhaseData.mem_rows.mp j.2.property,
    fun _ hg _ hk => (PhaseData.mem_fiber.mp hg).2.trans (PhaseData.mem_fiber.mp hk).2.symm⟩

namespace Chart

variable (m : Chart P)

theorem card (j) : (m.stack j).card = m.k :=
  congrArg (Nat.cast (R := ℝ)) (m.sheet.regular.count (PhaseData.mem_rows.mp j.2.property))

theorem total (H j) : (m.stack j).total (m.Q.highOrd H) * (P.L / P.e) = m.coeff * H := by
  rw [Stack.total, card, coeff]
  unfold Side.highOrd
  ring

theorem alt_eq (H j x) : (m.stack j).alt P (m.Q.highOrd H) x = m.alt H x := by
  rw [Stack.alt, total]
  rfl

end Chart

namespace Port

variable (p : Port s) (m m' : Chart P) (I : Zone)

abbrev zeta (d : ℝ) (j) : Sb (I.atW (p.jet m j)) :=
  (s.base.wild.tilt p.hub I.lo I.hi).choose (m.Q.highOrd p.H) (m.stack j) d

def crest (d : ℝ) (j : m.Piece) : Sb (I.atW p.slab) :=
  (p.emit m I j).push (p.zeta m I d j)

def swell (d : ℝ) : Sb (I.atW p.slab) :=
  p.tilt m I d (p.zeta m I d)

def seed (d : ℝ) (i : m.Slot) : Sb (I.atW p.slab) :=
  p.atom m I i ⊓ p.crest m I d (m.Q.pieceOf P i)

def gust (w : Wing P b h) (d : ℝ) : b.H h → Sb (I.atW p.slab) :=
  group w.tag (p.seed w.chart I d)

variable {d d' : ℝ} {q : Dial}

theorem crest_le (j) : p.crest m I d j ≤ p.swell m I d := p.push_tilt ..

theorem gust_le (w : Wing P b h) (v) :
    p.gust I w d v ≤ p.slot I w v ⊓ p.swell w.chart I d := by
  refine group_le _ _ ?_
  rintro i rfl
  exact inf_le_inf (p.le_slot I w i) (p.crest_le ..)

private theorem room (sharp : m.Sharp q p.H) (hi : d + q.maxAlt ≤ I.hi) (j) :
    d + (m.stack j).alt P (m.Q.highOrd p.H) (m.stack j).r ≤ I.hi := by
  rw [m.alt_eq]
  exact (add_le_add le_rfl (sharp.narrow j.1).upper).trans hi

variable [Finite G]

private theorem tiltLaw (j) :
    s.loc.TiltLaw P s.n p.hub (m.Q.highOrd p.H) (m.stack j) I.lo I.hi
      (fun d => p.zeta m I d j) :=
  (s.base.wild.tilt ..).choose_spec.1 (m.high_pos p.pos).le (s.valid m j)

theorem sandwich (sharp : m.Sharp q p.H) (lo : I.lo ≤ d) (hi : d + q.maxAlt ≤ I.hi) :
    p.Sandwich m I d (p.zeta m I d) := by
  intro j t ht
  have h := (p.tiltLaw m I j).sandwich lo (p.room m I sharp hi j) ht
  dsimp only at h
  rw [m.alt_eq, m.alt_eq] at h
  exact h

theorem crest_eq (sharp : m.Sharp q p.H) (coeff : m.coeff = m'.coeff)
    (lo : I.lo ≤ d) (hi : d + q.maxAlt ≤ I.hi)
    {j j'} (shift : (m.stack j).Shift P 0 (m'.stack j')) :
    I.through p.slab d ⊔ p.crest m I d j = I.through p.slab d ⊔ p.crest m' I d j' := by
  refine (s.base.wild.tilt ..).choose_spec.2 (m.high_pos p.pos).le (m'.high_pos p.pos).le
    (s.valid m j) (s.valid m' j') shift ?_ p.width_nonneg p.ok.hub.ge lo
    (p.room m I sharp hi j)
  apply mul_right_cancel₀ s.tame_pos.ne'
  rw [Chart.total, Chart.total, coeff]

theorem swell_eq {w : Wing P b h} {w' : Wing P b' h'} {g} (e : w.Aligned w' g 0)
    (sharp : w.chart.Sharp q p.H) (lo : I.lo ≤ d) (hi : d + q.maxAlt ≤ I.hi) :
    p.swell w.chart I d = p.swell w'.chart I d := by
  apply le_antisymm
  · refine sup_le le_sup_left (Finset.sup_le (fun j _ => ?_))
    obtain ⟨j', shift, _⟩ := e.forth j
    exact le_sup_right.trans ((p.crest_eq _ _ I sharp e.coeff lo hi shift).trans_le
      (sup_le le_sup_left (p.crest_le ..)))
  · refine sup_le le_sup_left (Finset.sup_le (fun j' _ => ?_))
    obtain ⟨j, shift⟩ := e.back j'
    exact le_sup_right.trans ((p.crest_eq _ _ I sharp e.coeff lo hi shift).symm.trans_le
      (sup_le le_sup_left (p.crest_le ..)))

variable [Nonempty G]

private theorem crest_span (sharp : m.Sharp q p.H)
    (lo : I.lo ≤ d) (inc : d ≤ d') (hi : d' + q.maxAlt ≤ I.hi)
    (j) (T : Sb (I.atW p.slab))
    (base : p.crest m I d j ≤ T)
    (single : ∀ i, m.Q.pieceOf P i = j → p.seed m I d' i ≤ T) :
    p.crest m I d' j ≤ T := by
  rw [crest, Mor.push_le_iff]
  have val := s.valid m j
  refine (p.tiltLaw m I j).span s.base.basic (m.high_pos p.pos).le val ?_ lo inc
    (p.room m I sharp hi j) _ ((Mor.push_le_iff ..).mp base) ?_

  · intro g hg k hk
    exact sharp.tame g (P.fiber_subset _ _ hg) k (P.fiber_subset _ _ hk) (val.row hg hk)
  · intro g hg
    let i : m.Slot := (j.1, ⟨g, P.fiber_subset _ _ hg⟩)
    have eq : m.Q.pieceOf P i = j := Prod.ext rfl (Subtype.ext (PhaseData.mem_fiber.mp hg).2)
    refine ((p.emit m I j).push_le_iff ..).mp ?_
    refine le_trans ?_ (single i eq)
    rw [seed, eq]
    refine le_inf (((p.emit m I j).push_mono inf_le_right).trans ?_)
      ((p.emit m I j).push_mono inf_le_left)
    let Y : Stack G := ⟨(m.stack j).l, (m.stack j).r, {g}⟩
    have y : Y.band = m.Q.slotBand i := by
      ext ⟨x, k⟩
      rw [Stack.mem_band, show Y.labels = _ from rfl, Finset.mem_singleton]
      exact Iff.rfl
    have sub : Y.band ≤ (m.stack j).band := by
      rintro ⟨x, k⟩
      rw [Stack.mem_band, Stack.mem_band]
      exact And.imp_right (fun h => Finset.singleton_subset_iff.mpr hg h)
    change ((s.loc.emit p.hub _ (m.stack j).band p.x).seg I.lo I.hi).push
      (s.loc.group _ _ _ _ _ Y) ≤ _
    rw [PlaceDiagram.group, ← Mor.range_seq, ← Mor.seg_seq,
      s.base.basic.send_emit p.width_nonneg le_rfl p.ok.hub.ge (m.high_pos p.pos).le le_rfl sub
        (s.piece_short m j), y]

private theorem crest_span' (w : Wing P b h) (sharp : w.chart.Sharp q p.H)
    (lo : I.lo ≤ d) (inc : d ≤ d') (hi : d' + q.maxAlt ≤ I.hi)
    (j) (T : Sb (I.atW p.slab))
    (base : p.swell w.chart I d ≤ T)
    (single : ∀ v, b.orb h v = w.orbit j → p.gust I w d' v ≤ T) :
    p.crest w.chart I d' j ≤ T := by
  refine p.crest_span _ I sharp lo inc hi j T ((p.crest_le ..).trans base) ?_
  rintro i rfl
  exact (le_group w.tag _ i).trans (single _ (w.tag_ok i))

theorem gust_span (w : Wing P b h) (sharp : w.chart.Sharp q p.H)
    (lo : I.lo ≤ d) (inc : d ≤ d') (hi : d' + q.maxAlt ≤ I.hi)
    (T : Sb (I.atW p.slab))
    (base : p.swell w.chart I d ≤ T)
    (cut : I.through p.slab d' ≤ T)
    (single : ∀ v, p.gust I w d' v ≤ T) :
    p.swell w.chart I d' ≤ T :=
  sup_le cut (Finset.sup_le (fun j _ =>
    p.crest_span' I w sharp lo inc hi j T base (fun v _ => single v)))

theorem gust_match {w : Wing P b h} {w' : Wing P b' h'} {g} (e : w.Aligned w' g 0)
    (sharp : w.chart.Sharp q p.H) (sharp' : w'.chart.Sharp q p.H)
    (lo : I.lo ≤ d) (inc : d ≤ d') (hi : d' + q.maxAlt ≤ I.hi)
    (T : Sb (I.atW p.slab))
    (base : p.swell w'.chart I d ≤ T)

    (cut : I.through p.slab d' ≤ T)
    (v)
    (single : ∀ v', b'.orb h' v' = g (b.orb h v) → p.gust I w' d' v' ≤ T) :
    p.gust I w d' v ≤ T := by
  refine group_le _ _ ?_
  rintro i rfl
  rw [w.tag_ok] at single
  obtain ⟨j', shift, tag⟩ := e.forth (w.chart.Q.pieceOf P i)
  rw [tag] at single
  exact inf_le_right.trans (le_sup_right.trans
    ((p.crest_eq _ _ I sharp e.coeff (lo.trans inc) hi shift).trans_le
      (sup_le cut (p.crest_span' I w' sharp' lo inc hi j' T base single))))

end Port

namespace Hull

open Classical

variable {H floor : ℝ} {z : Station A} {c : Course P b H floor} (u : Hull s z c)
variable [Finite G] [Nonempty G]
variable {I J : Zone}

private theorem accepts {h} (hc : ¬ b.Late h) :
    ∃ r, u.Accepts (u.port.swell (c.wing h).chart) r :=
  u.accepts_tilt hc (fun I _ => u.port.sandwich _ I (u.sharp h hc))

@[no_expose] def rig (h) (hc : ¬ b.Late h) := (u.accepts hc).choose

private theorem tilt (h) (hc : ¬ b.Late h) {d} (lo : I.lo ≤ d) (hi : d + c.dial.maxAlt ≤ I.hi) :
    (u.rig h hc).Tilt I d (u.port.swell (c.wing h).chart I d) :=
  (u.accepts hc).choose_spec.2 _ _ lo hi

def wind (h : b.High) : Wind c.dial.pace u.port.slab :=
  if hl : b.Late h then .calm _ _ else (u.rig h hl).wind

theorem trim (h l) : (u.wind h).Trim s.full (u.low l) := by
  rw [wind]
  split
  · apply Wind.trim_calm
    rw [u.port.len_full]
    exact (mul_le_mul_of_nonneg_left (u.defect l) (by norm_num)).trans u.small
  next hc => exact (u.accepts hc).choose_spec.1 l

theorem calm (h) (late : b.Late h) : (u.wind h).Still := by
  rw [wind, dite_eq_left late]
  exact Wind.still_calm ..

private theorem choose_eq {α : Type*} {p q : α → Prop} (eq : p = q)
    (hp : ∃ a, p a) (hq : ∃ a, q a) : hp.choose = hq.choose := by
  subst q; rfl

theorem same (h h') (ch : ¬ b.Late h) (ch' : ¬ b.Late h') (f) (m : b.Match h h' f) :
    u.wind h = u.wind h' := by
  rw [wind, dite_eq_right ch, wind, dite_eq_right ch']
  congr 1
  refine choose_eq (u.accepts_eq (fun I _ lo hi => ?_)) _ _
  exact u.port.swell_eq I (c.match_critical _ _ ch ch' f m) (u.sharp h ch) lo hi

variable (int : Interior c.dial.pace I J)
include int

private theorem base (h) (hc : ¬ b.Late h) :
    u.port.swell (c.wing h).chart I J.lo ≤ (u.wind h).slack I J.lo := by
  have hi : J.lo + c.dial.maxAlt ≤ I.hi := (add_le_add J.le le_rfl).trans int.room
  rw [wind, dite_eq_right hc]
  exact (u.tilt h hc int.sub.1 hi).slack int.sub.1 hi

private theorem cut (h) (hc : ¬ b.Late h) :
    I.through u.port.slab J.hi ≤ (u.wind h).slack I J.lo := by
  rw [wind, dite_eq_right hc]
  refine (u.rig h hc).through_le_slack I int.sub.1 ?_ ((add_le_add J.le le_rfl).trans int.room)
  rw [← show J.size = c.dial.step from int.fine, Zone.size, add_sub_cancel]

theorem gust_le (h) (hc : ¬ b.Late h) (v) :
    u.port.gust I (c.wing h) J.hi v ≤
      u.port.slot I (c.wing h) v ⊓ (u.wind h).slack I J.hi := by
  rw [wind, dite_eq_right hc]
  have lo := int.sub.1.trans J.le
  exact (u.port.gust_le I _ _).trans
    (inf_le_inf le_rfl ((u.tilt h hc lo int.room).slack lo int.room))

theorem cover (h) (hc : ¬ b.Late h)
    (T) (old : (u.wind h).slack I J.lo ≤ T)
    (gen : ∀ v, u.port.gust I (c.wing h) J.hi v ≤ T) :
    ∀ i ∈ (u.wind h).active, ((u.wind h).split I).block i ⊓
      I.through u.port.slab (J.hi + (u.wind h).offset i - c.dial.γ * J.size) ≤ T := by
  rw [wind, dite_eq_right hc, show J.size = c.dial.step from int.fine]
  intro i _
  exact ((u.tilt h hc (int.sub.1.trans J.le) int.room).cover int.room i).trans
    (u.port.gust_span I _ (u.sharp h hc) int.sub.1 J.le int.room T
      ((u.base int h hc).trans old) ((u.cut int h hc).trans old) gen)

theorem gust_match (h h') (ch : ¬ b.Late h) (ch' : ¬ b.Late h')
    (f) (m : b.Match h h' f) (v) (T) (old : (u.wind h).slack I J.lo ≤ T)
    (gen : ∀ v', b.orb h' v' = f (b.orb h v) → u.port.gust I (c.wing h') J.hi v' ≤ T) :
    u.port.gust I (c.wing h) J.hi v ≤ T := by
  rw [u.same _ _ ch ch' f m] at old
  exact u.port.gust_match I (c.match_critical _ _ ch ch' f m)
    (u.sharp h ch) (u.sharp h' ch') int.sub.1 J.le int.room T
    ((u.base int h' ch').trans old) ((u.cut int h' ch').trans old) v gen

end Hull
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage
