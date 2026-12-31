module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission.Prosper
public import OAI.NumberTheory.Langlands.Spec
import OAI.NumberTheory.Langlands.LatticeModifications.Hue
import OAI.NumberTheory.Langlands.Obs.Metric

/-!
# Equal-limit fees

For a live mission we can assess value using the terrain limit applied
to each remote word (before lag). Such fees thus agree for two missions
with equal limiting colors. We can transfer even when there is only
a one-way forcing relation (possibly across specialization).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Supply _root_.Topology

namespace Gears

lemma unit_mul_le {T : Type} (q : Gears) (d : ℕ) {A : Finset T}
    (x : T → Chip) (m : T → Micro) (ne : A.Nonempty)
    {r s : T → ℝ} {u : ℝ}
    (h : ∀ t ∈ A, u * r t ≤ s t) :
    u * q.unit d A r x m ≤ q.unit d A s x m := by
  let f (r : T → ℝ) t := toLex ((x t).speed (m t), q.boost d (r t) (x t) (m t))
  obtain ⟨i,hi,a⟩ := A.exists_mem_eq_sup' ne (f r)
  obtain ⟨j,hj,b⟩ := A.exists_mem_eq_sup' ne (f s)
  rw [unit,dite_eq_left ne,unit,dite_eq_left ne,a,b,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have le : f s i ≤ f s j := (Finset.le_sup' _ hi).trans_eq b
  have rev : f r j ≤ f r i := (Finset.le_sup' _ hj).trans_eq a
  have l := Prod.Lex.monotone_fst _ _ rev
  have w := ((Prod.Lex.le_iff.mp le).resolve_left l.not_gt).2
  apply le_trans _ w

  change u * (_ * _) ≤ _ * _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ hi) (by positivity)

variable {I T : Type} {U : Filter I} {A : Finset T}
  (q : Gears) (d : ℕ) {r s : I → T → ℝ}

private lemma unit_mul_lt {v : ℝ} (ne : A.Nonempty)
    (x : T → Chip) (m : I → T → Micro)
    (p : ∀ i t, 0 < r i t)
    (h : ∀ t ∈ A, Tendsto (fun i => s i t / r i t) U (𝓝 1))
    (hv : v < 1) :
    ∀ᶠ i in U, v * q.unit d A (r i) x (m i) < q.unit d A (s i) x (m i) := by
  obtain ⟨u,v',hu⟩ := exists_between hv
  have e : ∀ᶠ i in U, ∀ t : A, u < s i t / r i t :=
    eventually_all.mpr fun t => (h t t.prop).eventually (lt_mem_nhds hu)
  filter_upwards [e] with i hi
  apply (mul_lt_mul_of_pos_right v' (q.unit_pos _ _ _ _ (fun t _ => p i t))).trans_le
  apply q.unit_mul_le _ _ _ ne
  exact fun t ht => (le_div_iff₀ (p i t)).mp (hi ⟨t,ht⟩).le

lemma tendsto_unit_div
    (x : T → Chip) (m : I → T → Micro)
    (p : ∀ i t, 0 < r i t)
    (b : ∀ i t, 0 < s i t)
    (h : ∀ t ∈ A, Tendsto (fun i => s i t / r i t) U (𝓝 1)) :
    Tendsto (fun i => q.unit d A (s i) x (m i) / q.unit d A (r i) x (m i)) U (𝓝 1) := by
  rcases A.eq_empty_or_nonempty with e|ne
  · simp [e,tendsto_const_nhds]
  have pos i : 0 < q.unit d A (r i) x (m i) := q.unit_pos _ _ _ _ (fun t _ => p i t)
  apply tendsto_order.2
  constructor
  · intro v hv
    filter_upwards [q.unit_mul_lt d ne x m p h hv] with i hi using (lt_div_iff₀ (pos i)).mpr hi
  · intro v hv
    have g : ∀ t ∈ A, Tendsto (fun i => r i t / s i t) U (𝓝 1) :=
      fun t ht => by simpa using (h t ht).inv₀ one_ne_zero
    have v0 := zero_lt_one.trans hv
    filter_upwards [q.unit_mul_lt d ne x m b g (inv_lt_one_of_one_lt₀ hv)] with i hi
    exact (div_lt_iff₀ (pos i)).mpr ((inv_mul_lt_iff₀ v0).mp hi)

end Gears

namespace Schedule.Limit

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {I : Type} {U : UFrame I}
  {A : Badges} {s : Schedule c} {t : I → Schedule c}

private lemma ratioLim (h : Schedule.Limit U A t s) (b : Badge) (hb : b ∈ A) :
    Tendsto (fun i => (t i).ratio b) U.f (𝓝 (s.ratio b)) := by
  unfold Schedule.ratio
  apply Tendsto.mul
  · unfold ClockData.vol
    exact tendsto_finsetProd _ fun l _ =>
      ((tendsto_pi_nhds.mp (h.reference b hb)) l).rexp.pow _
  · unfold ClockData.speed ClockData.len
    exact tendsto_finsetProd _ fun _ _ =>
      (((tendsto_pi_nhds.mp (h.color b hb)) _).rexp.inv₀ (Real.exp_pos _).ne').pow _

lemma unit_parity (h : Schedule.Limit U A t s)
    (q : Gears) (x : Badge → Chip) (m : I → Badge → Micro) :
    Tendsto (fun i => A.unit q (t i) x (m i) / A.unit q s x (m i)) U.f (𝓝 1) := by
  have r (b : Badge) (hb : b ∈ A) :
      Tendsto (fun i => (t i).ratio b / s.ratio b) U.f (𝓝 1) := by
    simpa [div_self (s.ratio_pos b).ne'] using (h.ratioLim b hb).div_const (s.ratio b)
  unfold Badges.unit
  rw [← Finset.prod_const_one (M := ℝ) (s := A.slots)]
  simp_rw [← Finset.prod_div_distrib]
  apply tendsto_finsetProd
  intro j _
  exact q.tendsto_unit_div _ _ _ (fun _ b => s.ratio_pos b)
    (fun i b => (t i).ratio_pos b) (fun b hb => r _ (Badges.mem_atSlot.mp hb).1)

end Schedule.Limit

namespace Mission.Fee

variable {I J : Type} {U : UFrame I} {V : UFrame J}

noncomputable abbrev pull (f : Fee U) (g : V.Reindex U) : Fee V :=
  ⟨f.d ∘ g, fun _ => f.pos _, f.v⟩

lemma within_pull {f : Fee U} {a} (g : V.Reindex U) :
    (f.pull g).Within (a ∘ g) ↔ f.Within a := by
  unfold Within
  apply forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← g.eventually_iff]; rfl


variable {f g : Fee U} {a : I → ℝ}

/-- Price comparison across different unit systems. -/
lemma Within.rescale (h : f.Within a) {c : ℝ}
    (d : Tendsto (fun i => f.d i / g.d i) U.f (𝓝 c)) (v : f.v * c ≤ g.v) :
    g.Within a := by
  intro ε e
  have t : Tendsto (fun x => (f.v + x) * c) (𝓝[>] (0 : ℝ)) (𝓝 ((f.v + 0) * c)) :=
    (tendsto_const_nhds.add (tendsto_id'.mpr nhdsWithin_le_nhds)).mul tendsto_const_nhds
  have j : (f.v + 0) * c < g.v + ε := by linarith
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd,hδ⟩ := (pos.and (t.eventually (gt_mem_nhds j))).exists
  have l : Tendsto (fun i => (f.v + δ) * (f.d i / g.d i)) U.f (𝓝 ((f.v + δ) * c)) :=
    tendsto_const_nhds.mul d
  filter_upwards [h δ hd, l.eventually (gt_mem_nhds hδ)] with i hi x
  rw [← mul_div_assoc, div_lt_iff₀ (g.pos i)] at x
  exact hi.trans x.le


lemma parity_iff (d : Tendsto (fun i => f.d i / g.d i) U.f (𝓝 1)) (v : f.v = g.v) :
    f.Within a ↔ g.Within a := by
  have e : Tendsto (fun i => g.d i / f.d i) U.f (𝓝 1) := by
    simpa using d.inv₀ one_ne_zero
  exact ⟨fun h => h.rescale d (by simpa using v.le),
    fun h => h.rescale e (by simpa using v.ge)⟩

end Mission.Fee

noncomputable section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop} {I : Type}

namespace Terrain

variable {p p' : Nat.Primes} {l : S.Scope p} {l' : S.Scope p'}
  {y y' : ℕ → S.QuakeShape}

def parity (t : Terrain l y) (q : Gears) (U : UFrame I) (z : I → Badge → ℕ) (A : Badges) :
    Mission.Fee U :=
  ⟨fun i => t.unit q (A.withZoom (z i)), fun _ => unit_pos .., t.sched.harvest A⟩


lemma parity_congr {t : Terrain l y} {t' : Terrain l' y'}
    {q : Gears} {U : UFrame I} {z : I → Badge → ℕ} {A : Badges}
    (h : ∀ c ∈ A.face, t.colors c = t'.colors c) :
    t.parity q U z A = t'.parity q U z A := by
  let b : Terrain l y := ⟨t'.colors,t'.side,t.venue⟩
  change _ = b.parity q U z A
  unfold parity
  congr 1
  · funext i
    exact unit_congr (by rw [Badges.forget_withZoom]; exact h) _
  · exact harvest_congr h

end Terrain

namespace Mission.Run

variable [GenericKit.{0}] [VelocityKit.{0}]
  {T T' : I → WireSys B.N} {o o' : Outpost B}
  {l : S.Scope o.p} {l' : S.Scope o'.p} {y y' : ℕ → S.QuakeShape}
  {r : Run T o l y} {r' : Run T' o' l' y'} {U : UFrame I}
  {t : Terrain l y} {t' : Terrain l' y'}
  {z : I → Badge → ℕ} {A : Badges}

lemma Live.parity (h : r.Live U t z A) :
    Tendsto (fun j =>
      (r.fee U t z A).d j / (t.parity B.gears U z A).d j.1) (r.during U).f (𝓝 1) := by
  simp only [fee, cap, Terrain.prize_unit, Terrain.parity, Terrain.unit_withZoom]
  exact h.valid.s.unit_parity _ _ (fun j => (Terrain.lens (z j.1)).micro)


theorem Live.win_parity (h : r.Live U t z A) {x} :
    r.Wins U t z A x ↔
      r.Earns U t z A x ∧ (t.parity B.gears U z A).Within (fun i => rk (x i)) := by
  rw [h.wins_iff, ← Fee.within_pull (r.down U)]
  exact and_congr Iff.rfl (Fee.parity_iff h.parity rfl)

/-- Bid induced by specialization of some offer. -/
def Arises (r : Run T o l y) (U : UFrame I)
    (g : ∀ i, (T i).Spec (T' i)) {w : I → Sigils} (d' : Bid S T' w) : Prop :=
  ∃ d, r.Offered U d ∧ ∀ᶠ i in U.f, (g i).sp (d i) = d' i

theorem Live.tie (h : r.Live U t z A) (h' : r'.Live U t' z A)
    (g : ∀ i, (T i).Spec (T' i))
    (e : ∀ c ∈ A.face, t.colors c = t'.colors c)
    (k : r'.Rallies U (fun i => A.withZoom (z i)) (r.Arises U g))
    {x} (w : r.Wins U t z A x) :
    r'.Wins U t' z A (fun i => (g i).sp (x i)) := by
  obtain ⟨hits, cost⟩ := h.win_parity.mp w
  apply h'.win_parity.mpr
  constructor
  · apply (r'.holds_iff ..).mp
    refine k _ ?_ _ (h'.works.takes _)
    rintro d' - ⟨d,hd,eq⟩
    have hail := h.works.hails hd (h.works.takes x) ((r.holds_iff ..).mpr hits)

    intro ε he
    filter_upwards [eq, hail ε he] with i hi hj
    rw [← hi]
    apply le_trans _ hj
    exact ((g i).obs.gap_sp_le (d i) (x i)).trans_eq (one_mul _)
  · rw [← Terrain.parity_congr e]
    simpa only [WireSys.Spec.rk_sp] using cost

end Mission.Run
end
end OAI.NumberTheory.Langlands.LatticeModifications
