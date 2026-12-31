module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Jar.Debt
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Pin

/-!
# Guarding the jar: ordinary gifts and uniform menus

Produces stalls for use with `Jar.collected`, within the requested mask.
In CM mode, produces prompts instead: any satisfactory answer reaches
the length target. This gives `Vera`. With no CM constraint
we can pin to the tag alone (`Pins`); for this version we also
export compact choices of masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter _root_.Topology Anchor Link

open MGL

section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

private def close (W : Plaque S) : Plaque S :=
  ⟨closure W, ⟨⟨isClosed_closure.measurableSet,
    MeasureTheory.measure_mono_null frontier_closure_subset W.property.null⟩,
    by rw [closure_closure]; exact W.property.compact⟩⟩

private def seat (p : Portico S) : Portico S := ⟨p.d, close p.U, close p.V⟩

private lemma seat_inside {Ω : Plaque S} {p : Portico S} (g : p.Inside Ω) :
    (seat p).Inside Ω := by
  intro u hu v hv
  change u ∈ closure (closure _) at hu
  change v ∈ closure (closure _) at hv
  rw [closure_closure] at hu hv
  exact g u hu v hv

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {b : Banner l a} {Ω : Plaque S}

private def pin (r : Request b Ω) (q : ℚ × ℚ) : Pin l a where
  port := seat (r.port r.nonempty.choose)
  left := r.U.property.compact
  right := r.V.property.compact
  y := r.target
  fare := q

private lemma reads (r : Request b Ω) :
    b.Reads (seat (r.port r.nonempty.choose)) := by
  obtain ⟨_,_,rd,u,v⟩ := r.thick _ r.nonempty.choose_spec
  exact rd.sub ⟨rfl, u.trans interior_subset, v.trans interior_subset⟩

private lemma clear {G : Finset (Subgroup l.J)} {K : Subgroup l.J} {r : Request b Ω} (mem : K ∈ G) (h : r.Room G) (q : ℚ × ℚ) :
    Portico.Clear l K (pin r q).port := by
  have e (U : Plaque S) : closure (close U : Set (Offset S.n F)) =
      closure (U : Set (Offset S.n F)) := closure_closure
  simpa only [Portico.Clear, pin, seat, Request.port, e] using h K mem _ r.nonempty.choose_spec

end

lemma tariff_nonneg {I : Type} {U : UFrame I} {L : I → Type}
    [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]
    {T : Tariff U L} (x : T.Space) : 0 ≤ rk x :=
  T.space_base ▸ rk_mono (show ⊥ ≤ x from bot_le)

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {n : Cradle l a} {μ ρ ε : ℝ} {Ω : Plaque S}
    {m : Manifest b n μ}


variable {p : Provision o l} {mode : Mode (bed n)}
    (J : Jar p m mode Ω ρ) {ι : Type}


variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
variable {P : Placard o b T s} {U : UFrame I}
    {c : ι → b.Stall (venues T)}


lemma Placard.Equipped.synch (h : P.Equipped U m) :
    ∀ᶠ i in U.f, TagSynch m.d ((T i).venue.tag b.x) (Cradle.residual _ _) := by
  obtain ⟨α, L, e, w, hw⟩ := h 1 one_pos
  apply w.mpr
  filter_upwards [hw] with j hj
  obtain ⟨r, t, st⟩ := hj
  obtain ⟨g, -, around⟩ := st.around
  have sh := around.shallow
  rw [m.fit.base] at sh
  have hx : b.x ∈ r.A.slots := by simp [st.part.slots]
  have v : ∀ᶠ i in (e j).f, TagSynch m.d ((T i).venue.tag b.x)
      ((r.land T t).v0.tag b.x) :=
    eventually_all.mpr fun a => st.valid.v b.x hx a m.d
  exact v.mono fun i hi => hi.trans sh


namespace Jar
variable [HaveLocale] [BT.AptAPI.{0}]

include J in
/-- Close the ports: guarding is preserved, even though we
no longer ask the stalls to lie within the requests. -/
lemma pin_cover (dark : mode.light = none) (depth : mode.d = m.d) :
    Pin.Covers o m Ω ρ := by
  intro K hK
  obtain ⟨D, good, room, g⟩ := J.rope.sketch.spacious b hK
    (S.levels.isCompact (J.rope.tier J.k)) J.Λ.isJordan.compact J.inside
  let k : Card b mode Ω :=
    ⟨_, J.rope.sketch.pos, _, J.rope.sketch.margin, D, good, J.rope.grid, J.rope.fits⟩
  refine ⟨J.list k.requests, inferInstance, fun i => pin i.1.1 i.2.1,
    fun i _ hk => clear hk (room _ i.1.2) _, ?_⟩
  intro I T s P U _ equip inv
  let c : k.requests → b.Stall (venues T) := k.actual _
  have time : b.Timed mode J.rope.sketch.H U (venues T) := by
    filter_upwards [Placard.Equipped.synch equip] with i hi
    exact ⟨depth.symm ▸ hi, by simp [dark]⟩
  have play := k.play_actual m.bower.root time
  have hc : J.Open U c :=
    ⟨time, play.valid, (g time play.served).mono (Set.Subset.refl _) subset_closure⟩
  let c' : k.requests → b.Stall (venues T) := fun i => ⟨seat (c i).port,(c i).c⟩
  have hc' : J.Open U c' := by
    refine ⟨time, fun i => ⟨reads i.1, (hc.valid i).2⟩, ?_⟩
    filter_upwards [hc.guard] with j gj t ht e he g hg
    obtain ⟨i,y,h,u,a,z,rest⟩ := gj t ht e he g hg
    exact ⟨i,y,h,u,subset_closure a,subset_closure z,rest⟩
  exact J.collected equip inv hc' (fun i => seat_inside (play.inside i))

omit [HaveLocale] [BT.AptAPI] in
lemma cm (light : mode.light ≠ none) {t : Target l a}
    (h : mode.Good J.rope.sketch.H J.rope.sketch.δ t) :
    ∃ B, t = n.cm B ∧ Tender b n B := by
  unfold Tender
  rw [m.bower.root]
  exact h.toric light

include J in
lemma menu {z : S.Timbre o.p} (light : mode.light = some z)
    (depth : mode.d = m.d) :
    ∃ M : Menu b n Ω, M.Capacity o m z ρ := by
  classical
  obtain ⟨D, good, g⟩ := J.rope.sketch.requests b
    (S.levels.isCompact (J.rope.tier J.k)) J.Λ.isJordan.compact J.inside
  choose aux target tender using
    fun d : D => J.cm (by simp [light]) (good d d.2)
  let f : D → Prompt b n Ω := fun d =>
    let e := d.1.nonempty
    ⟨d.1.port e.choose, d.1.reads _ e.choose_spec, d.1.inside _ e.choose_spec, aux d, tender d⟩
  let M : Menu b n Ω := ⟨_, J.rope.sketch.pos, Finset.univ.image f, J.rope.grid, J.rope.fits⟩
  refine ⟨M, ?_⟩
  intro I T s P U ci equip inv match_z x answer
  let c : M.prompts → b.Stall (venues T) := fun j => ⟨j.1.port, x j⟩
  have time : b.Timed mode J.rope.sketch.H U (venues T) := by
    filter_upwards [Placard.Equipped.synch equip, match_z] with i hi hi'
    refine ⟨depth.symm ▸ hi, fun z' hz => ?_⟩
    rw [light] at hz
    cases hz
    exact hi'
  have valid (j : M.prompts) : (c j).Valid U := by
    refine ⟨j.1.reads, ?_⟩
    have real : mode.Good J.rope.sketch.H J.rope.sketch.δ (n.cm j.1.aux) := by
      obtain ⟨d, -, eq⟩ := Finset.mem_image.mp j.2
      rw [← eq]
      exact (target d) ▸ good d d.2
    exact real.nears J.rope.sketch.pos J.rope.sketch.margin m.bower.root time
      (s := c j) (answer j)
  have served (r) (hr : r ∈ D) : r.Served U J.rope.sketch.H c := by
    let d : D := ⟨r, hr⟩
    let j : M.prompts := ⟨f d, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    refine ⟨_, r.nonempty.choose_spec, fun _ hu _ hv => ⟨j, ?_, rfl, hu, hv⟩⟩
    change (c j).Reaches _ _ d.1.target
    rw [target]
    exact answer j
  have hc : J.Open U c :=
    ⟨time, valid, (g time served).mono (Set.Subset.refl _) subset_closure⟩
  exact J.collected equip inv hc (fun j => j.1.inside)

end Jar


variable (p) [HaveLocale] [BT.AptAPI.{0}]
include p

theorem Provision.pins : Pins o l := by
  intro a b n μ m ε hε
  let mode : Mode (bed n) := ⟨_, m.pos, none, by simp⟩
  filter_upwards [jars p m mode hε] with Ω h
  rcases (show 0 ≤ area Ω from MeasureTheory.measureReal_nonneg).eq_or_lt with he|hp
  · rw [budget, ← he, mul_zero]
    intro K hK
    refine ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, ?_⟩
    intro _ _ _ _ _ _ _ _
    exact ⟨fun i => i.elim, tariff_nonneg _, fun _ _ => tariff_nonneg _⟩
  obtain ⟨J⟩ := h hp
  exact J.pin_cover rfl rfl

lemma floor [U.CI] (equip : P.Equipped U m) (inv : P.Invests U μ) (hε : 0 < ε) :
    ∀ᶠ Ω in Mask.tiny,
      budget (μ-ε) Ω ≤ rk (P.gift U Ω) ∧
      ∀ W, Tendsto W U.f atTop → budget (μ-ε) Ω ≤ rk (P.giftW U W Ω) := by
  filter_upwards [p.pins m ε hε] with Ω h
  obtain ⟨ι,_,_,_,good⟩ := h ∅ (by simp)
  obtain ⟨ok, lower, broad⟩ := good equip inv
  exact ⟨lower.trans (rk_mono (Finset.sup_le fun i _ => inv.upper (ok i))),
    fun W hw => (broad W hw).trans (rk_mono (Finset.sup_le fun i _ =>
      (inv.deploys (hw.eventually (eventually_gt_atTop 0))).upper (ok i)))⟩

theorem Provision.vera : Vera o l where
  menu {a b n μ} m {z} shine {ε} hε := by
    let mode : Mode (bed n) :=
      ⟨_, m.pos, some z, by rintro _ hz; cases hz; exact shine⟩
    filter_upwards [jars p m mode hε] with Ω h
    rcases (show 0 ≤ area Ω from MeasureTheory.measureReal_nonneg).eq_or_lt with he|hp
    · let M : Menu b n Ω := ⟨1, one_pos, ∅, ∅, by simp⟩
      rw [budget, ← he, mul_zero]
      refine ⟨M, ?_⟩
      intro I T s P U ci eq inv syn c ans
      exact ⟨fun i => (Finset.notMem_empty _ i.1.2).elim, tariff_nonneg _, fun _ _ => tariff_nonneg _⟩
    obtain ⟨J⟩ := h hp
    exact J.menu rfl rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
