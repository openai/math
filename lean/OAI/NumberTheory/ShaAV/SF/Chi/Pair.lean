module

public import OAI.NumberTheory.ShaFiniteness.Chi.Opp
public import OAI.NumberTheory.ShaAV.SF.Chi.Dose
public import OAI.NumberTheory.ShaAV.SF.Activation.Pulse
public import OAI.NumberTheory.ShaAV.SF.Activation.Show

/- Modified from ShaFiniteness.Chi.Pair; see also credits in ShaFiniteness. -/

/-!
# A pair of oppositely marked flags in the slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Activation.SceneV
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

structure Duo where
  v : VPlace d.K d.arena.p
  neg : c.S.State
  ch : c.S.meter.Ch c.l.mark.bits neg
  zero : cadd (c.marker v) neg = 0
  g : FinEmb d.K d.arena.p → d.script.Br → Gate
  hg (w σ) : (g w σ).On c.l.mark.bits
  tag (w σ x) : c.key w σ (c.l.mark (g w σ x)) = c.tag v (c.l.mark x)

lemma marker_dep (v) : DependsOn (c.tag v ∘ c.l.mark) c.l.mark.bits :=
  c.l.mark.dep.map _

instance : Nonempty c.Duo := by
  obtain ⟨v⟩ : Nonempty (VPlace d.K d.arena.p) := inferInstance
  obtain ⟨y,hy,h⟩ := (c.ch_marker v).exists_opp
  choose g hg tag using fun w σ => (c.balanced (VPlace.mk ((w : FinEmb d.K d.arena.p).comp
    (σ : d.script.Br)))).exists_gate_on (c.balanced v) (c.marker_dep _) (c.marker_dep _)
  exact ⟨v,y,hy,h,g,hg,tag⟩

lemma norm_ch {x : c.S.State} (hx : c.S.meter.Ch c.l.mark.bits x)
    (hs : size x ^ 2 = Real.log (Nat.card c.α) / u.h) : Chi.Normal u.base x := by
  obtain ⟨z,-,rfl⟩ := hx
  rw [c.S.meter.size_eval_sq, c.S.rate_state, one_mul] at hs
  refine ⟨_, ?_, ?_, c.S.meter.law_eval z⟩ <;>
    rw [Real.coe_toNNReal _ (varianceBits_nonneg _), hs]
  · exact (one_le_div u.h_pos).mpr c.entropy_lo
  · exact (div_le_iff₀ u.h_pos).mpr c.entropy_hi

namespace Duo
variable {c} (m : c.Duo)

lemma opp : Chi.Opp u.base (c.marker m.v) m.neg := by
  have s : size (c.marker m.v) ^ 2 = Real.log (Nat.card c.α) / u.h := by
    rw [marker, c.S.meter.size_f_sq u.base (c.balanced _), c.S.rate_state, one_mul]
  have h := dist_cadd_left (c.marker m.v) m.neg
  rw [m.zero, dist_origin_left] at h
  refine ⟨c.norm_ch (c.ch_marker _) s, c.norm_ch m.ch (h ▸ s), m.zero, ?_⟩
  rw [s, c.S.rate_state, one_mul]
  exact (div_le_iff₀ u.h_pos).mpr c.entropy_hi

abbrev src : c.Flag := c.showFlag (c.marker m.v)
abbrev dst : c.Flag := c.showFlag m.neg

lemma source : Chi.Opp u.base m.src m.dst :=
  m.opp.transport (c.S.embed_realize _)

def fst (w : FinEmb d.K d.arena.p) : c.Flag := c.P.route (m.g w) m.src
def snd (w : FinEmb d.K d.arena.p) : c.Flag := c.P.route (m.g w) m.dst

lemma destination (w) : Chi.Opp u.base (m.fst w) (m.snd w) :=
  m.source.transport (warpIso _).embed

lemma cheapNeg : Lives c.S.cheapLattice m.neg := by
  obtain ⟨z,-,e⟩ := m.ch
  rw [← e]
  exact fun t => c.S.cheap_eval ..

lemma send (w σ) :
    c.S.meter.act (m.g w σ) (c.marker m.v) = c.marker (VPlace.mk (w.comp σ)) := by
  refine c.S.meter.act_f _ _ (c.balanced _) (c.balanced _) fun x y => ?_
  change _ ↔ c.key w σ (c.l.mark (m.g w σ x)) = c.key w σ (c.l.mark (m.g w σ y))
  rw [m.tag, m.tag]
  rfl

lemma conjugate (w a) :
    c.ripple w a * m.g w = m.g w * (fun σ => c.l.shift (a σ ∘ c.tag m.v)) := by
  funext σ
  rw [Pi.mul_apply, Pi.mul_apply, ripple]
  have e := c.l.y.dep.gate_eq (m.hg w σ) (Finset.disjoint_coe.mpr c.l.disj)
  apply Gate.ext
  intro x
  rw [Gate.mul_apply, Gate.mul_apply]
  apply c.l.y.eq_of_eq_and_out
  · rw [c.l.y_shift, e, e, c.l.y_shift, Function.comp_apply, m.tag]
    rfl
  · intro i hi
    rw [c.l.shift_out _ _ hi]
    by_cases j : i ∈ (c.l.mark.bits : Set ℕ)
    · exact (m.hg w σ).agree (c.l.mark.eq_iff.mp (c.l.mark_shift _ _).symm) i j
    rw [(m.hg w σ).out _ j, (m.hg w σ).out _ j, c.l.shift_out _ _ hi]

variable {Y : c.Flag}

lemma orthos (seed : c.Pulse Y) (w) : pair (m.snd w) Y = 0 ∧ pair Y (m.fst w) = 0 := by
  rw [OAI.NumberTheory.HeckeWeil.AR.pair_comm, ← seed.fixed _ (m.hg w), snd, fst, c.P.pair_route, c.P.pair_route]
  exact ⟨seed.ortho m.ch, seed.ortho (c.ch_marker _)⟩

lemma absorb (seed : c.Pulse Y) (w a) :
    dist (c.P.route (c.ripple w a) (cadd Y (m.fst w))) (cadd Y (m.fst w)) ^ 2 ≤
      scale c.q / u.L ^ (0.2:ℝ) := by
  rw [← seed.fixed _ (m.hg w), fst, ← c.P.route_cadd, ← c.P.route_mul,
    m.conjugate, c.P.route_mul, c.P.dist_route]
  exact seed.absorb ..

end Duo
end Activation.SceneV
end OAI.NumberTheory.ShaFiniteness
