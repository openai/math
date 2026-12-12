module

public import OAI.NumberTheory.Transcendence.Modularity.Setup
public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthSpec
public import OAI.NumberTheory.Transcendence.Modularity.Descent.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
import OAI.NumberTheory.Transcendence.Modularity.Pat.Probes
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob


noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume

open Nat (Primes)
open Arith Arith.Local IsLocalRing Filter

variable {p : Primes}
    {ρ : Res p} {S : Finset Primes} {P : Panel}
    {B : (q : Primes) → GR (GQp q) (OBar p) → Prop}
    (setup : Setup ρ S P B)
    {x : ℕ} {Q : Finset Primes}

section
variable [Packets]
variable {e : Entry} {r : GR GQ (OBar p)}

include setup

private lemma Sample.good (h : Sample ρ P x Q e r) (q : Primes) (hq : q ∉ S) (hn : q ∉ Q) :
    e.Good q := by
  apply (Probe.sph_hits (p := p) _).mp
  rw [← setup.support q hq]
  exact h.hits q hn

private lemma Sample.point (h : Sample ρ P x Q e r) (dj : Disjoint Q S) :
    Def.Point ρ S Q B r where
  continuous := h.attach.continuous
  reduce := h.attach.reduce
  odd := h.attach.odd
  unram q hq hn := h.attach.unram (ne_of_mem_of_not_mem setup.p_mem hq).symm
    (h.good setup q hq hn)
  tame q hq ne := (setup.condition q hq ne _ _ h.residual h.attach
    (h.hits q (Finset.disjoint_right.mp dj hq))).1
  tameDet hp q hq ne := (setup.condition q hq ne _ _ h.residual h.attach
    (h.hits q (Finset.disjoint_right.mp dj hq))).2 hp
  auxDet _ := h.sign

end

variable {F : CoeffField p}

/-- One family after choosing suitable auxiliary primes. -/
private structure Batch (P : Panel) (sys : Def.RingSystem ρ F S B)
    (target : Option (GR GQ (OBar p))) (C : ℕ) (z : sys.R) (x : ℕ) where
  Q : Finset Primes
  disjoint : Disjoint Q S
  card : Q.card = sys.m
  congr : ∀ q ∈ Q, q.val ≡ 1 [MOD p.val ^ 2]
  nonzero : p.val ≠ 2 → ∀ q ∈ Q, ρ.gap q ≠ 0
  gap : ∀ t ∈ target, ∀ q ∈ Q, 1 ≤ ‖t.gap q‖ * (p.val : ℝ) ^ C
  handles : Def.Handles ρ S Q B sys.R sys.gap sys.b
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  e : I → Entry
  r : I → GR GQ (OBar p)
  sample : ∀ i, Sample ρ P x Q (e i) (r i)
  wide : Wide sys.b z x r

attribute [local instance] Batch.fin Batch.nonempty

include setup in
/-- The common construction. -/
private theorem batches (defThm : Def.SystemExists) [GrowthTheory]
    (target : Option (GR GQ (OBar p)))
    (ht : ∀ t ∈ target, Continuous t ∧ t.reduceBar = ρ.toBar) :
    ∃ (F : CoeffField p) (sys : Def.RingSystem ρ F S B) (C : ℕ),
      ∀ z : sys.R, ∀ᶠ x in atTop, Nonempty (Batch P sys target C z x) := by
  obtain ⟨F, ⟨sys⟩, grow⟩ := ((defThm p ρ setup.good S B setup.p_mem setup.unram setup.goodAt).and
    (GrowthTheory.growth setup.good setup.panel setup.occurs)).exists
  obtain ⟨C, -, pick⟩ := sys.canChoose target ht
  let := sys.domain
  let := sys.torsionFree
  refine ⟨F, sys, C, fun z => ?_⟩
  have hd : ringKrullDim sys.R ≤ 4 + 2*sys.m + sys.b := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using sys.dim
  filter_upwards [grow sys.b sys.m C sys.R sys.domain
    (FaithfulSMul.algebraMap_injective _ _) hd z] with x build
  obtain ⟨d, I, inst, e, r, -, sample, aux⟩ := build
  obtain ⟨Q, chosen, handles⟩ := pick (max d 2) I r
    (fun i => (sample i).attach.continuous) (fun i => (sample i).attach.reduce)
  have fresh : P.Fresh p Q := by
    intro q hq
    have hn := Finset.disjoint_left.mp chosen.disjoint hq
    exact ⟨(ne_of_mem_of_not_mem setup.p_mem hn).symm, setup.support q hn⟩
  have congr (n : ℕ) (hn : n ≤ max d 2) (q : Primes) (hq : q ∈ Q) : q.val ≡ 1 [MOD p.val ^ n] :=
    (chosen.modEq q hq).of_dvd (pow_dvd_pow _ hn)
  obtain ⟨s, hs, gap⟩ := chosen.many
  obtain ⟨J, fin, e', r', ne, sample', wide⟩ := aux Q chosen.card fresh (congr d (le_max_left ..))
    s (by simpa only [Nat.card_eq_fintype_card] using hs) gap
  exact ⟨⟨Q, chosen.disjoint, chosen.card, congr 2 (le_max_right ..), chosen.nonzero, chosen.target,
    handles, J, e', r', sample', wide⟩⟩

private lemma Wide.gap_pow {O : Type} [CommRing O] [IsLocalRing O] [Algebra O (OBar p)]
    {b n : ℕ} {R : CNL O} {w : R} {I : Type} [Fintype I]
    {r : I → GR GQ (OBar p)} (h : Wide b (w^n) x r) {s : Primes}
    (f : R →ₐ[O] MvPowerSeries (Fin b) (tester O r)) (hf : Function.Surjective f)
    (hw : w ^ n ∉ (maximalIdeal O).map (algebraMap O R))
    (hs : f w = MvPowerSeries.C (tester.gap O r s)) :
    tester.gap (OBar p) r s ^ n ∉
      (maximalIdeal (OBar p)).map (algebraMap _ (tester (OBar p) r)) := by
  have a := h.nonvanish f hf hw (tester.gap O r s ^ n) (by rw [map_pow, hs, map_pow])
  rw [map_pow] at a
  exact a

/-- BM application: choose the function z to be a power of the gap.
Its survival in the special fiber is guaranteed by the deformation
system and local gap witness; now it must also survive in the tester. -/
public theorem BM.assemblyStep [Packets] (defThm : Def.SystemExists) [GrowthTheory] : BM := by
  intro p hp ρ S P B setup s hs ne witness
  obtain ⟨F, sys, C, batches⟩ := batches setup defThm none (by simp)
  refine ⟨sys.m, fun n => ?_⟩
  obtain ⟨x, ⟨b⟩⟩ := (batches (sys.gap s ^ n)).exists
  refine ⟨b.Q, b.I, inferInstance, b.e, b.r, b.disjoint, b.card, b.congr, b.nonzero hp,
    inferInstance,
    fun i => (b.sample i).residual, fun i => (b.sample i).attach,
    fun i => (b.sample i).hits, fun i => (b.sample i).dia, ?_⟩
  obtain ⟨φ, surj, gap⟩ := b.handles b.I b.r (fun i => (b.sample i).point setup b.disjoint)
  exact b.wide.gap_pow φ surj (sys.gap_pow s hs ne witness n) (gap s hs ne)

include setup in
private theorem target_point (t : GR GQ ℤ_[p]) (a : Primes → ℤ) (hc : t.Candidate a)
    (hr : t.reduce = ρ) (hu : ∀ q ∉ S, (t.loc q).Unram)
    (ht : ∀ q ∈ S, q ≠ p → B q ((t.map (algebraMap _ _)).loc q))
    (disjoint : Disjoint Q S) :
    Def.Point ρ S Q B (t.map (algebraMap _ _)) := by
  have det (q : Primes) (ne : q ≠ p) (g : GQp q) (hg : g ∈ inertia q) :
      ((t.map (algebraMap _ (OBar p))).loc q).det g = 1 := by
    have he : cycQ p (loc q g) = 1 := cycQ_inertia (embed q) hg (fun e => ne (Subtype.ext e))
    rw [GR.det_loc, GR.det_map, hc.det_cyc, he, map_one]
  refine { continuous := GR.continuous_map hc.continuous (continuous_algebraMap ..)
           reduce := by rw [GR.reduceBar_zp, hr]
           unram := fun q hq _ => (hu q hq).map _
           tame := ht
           tameDet := fun _ q _ ne => det q ne
           auxDet := ?_
           odd := ?_ }
  · intro _ q hq
    apply det q ((ne_of_mem_of_not_mem setup.p_mem (Finset.disjoint_left.mp disjoint hq)).symm)
    have he : unitIn q (-1) = -1 := Units.ext (by simp [unitIn])
    rw [← he]
    exact art_unit_mem _
  · rw [GR.det_map, hc.det_cyc, cycQ_conjQ]
    ext : 1
    simp

/-- Modularity lifting application. Append the target to the output family of a batch.
It lies on the same ring. The width clause interpolates it with high precision,
giving a stage for descent. -/
public theorem Lift.assemblyStep [Packets] (defThm : Def.SystemExists) [GrowthTheory]
    [Descent.Criterion] : Lift := by
  intro p ρ S P B setup t a hc hr hu htr hasse ht
  subst ρ
  let y := t.map (algebraMap _ (OBar p))
  have point (Q) (dj : Disjoint Q S) : Def.Point t.reduce S Q B y :=
    target_point setup t a hc rfl hu ht dj
  obtain ⟨F, sys, C, batches⟩ := batches setup defThm (some y) (by
    rintro _ ⟨⟩
    have h := point ∅ (by simp)
    exact ⟨h.continuous, h.reduce⟩)
  choose level bound using fun q => (P q).exists_prin p
  let D : Descent.Config p := ⟨t, a, S, setup.p_mem, hc, hu, htr, hasse, level, sys.m, C⟩
  apply Descent.Criterion.solve D
  filter_upwards [batches 0] with x hx
  obtain ⟨b⟩ := hx
  let t₀ := t.map (algebraMap _ (integers F))
  have hy : t₀.map (algebraMap _ _) = y := by
    unfold t₀ y
    rw [GR.map_map, ← IsScalarTower.algebraMap_eq]
  let r := Option.elim' (t₀.map (algebraMap _ _)) b.r
  have hp : ∀ i, Def.Point t.reduce S b.Q B (r i)
    | none => by
      change Def.Point _ _ _ _ (t₀.map (algebraMap _ (OBar p)))
      rw [hy]
      exact point _ b.disjoint
    | some i => (b.sample i).point setup b.disjoint
  obtain ⟨φ, surj, -⟩ := b.handles _ r hp
  obtain ⟨c, interp⟩ := b.wide.interp t₀ φ surj
  refine ⟨{
    Q := b.Q
    disjoint := b.disjoint
    card := b.card
    congr := b.congr
    gap := ?_
    I := b.I
    r := r
    target := hy
    e := b.e
    weight := fun i => ⟨(b.sample i).m_le, (b.sample i).i_le⟩
    residual := fun i => (b.sample i).residual
    attached := fun i => (b.sample i).attach
    bounded := fun i q hq => (Probe.prin_hits ..).mp
      (bound q _ ((b.sample i).hits q (Finset.disjoint_right.mp b.disjoint hq)))
    dia := ?_
    good := fun i => (b.sample i).good setup
    c := c
    interp := interp
  }⟩
  · intro q hq
    have gap := b.gap _ rfl q hq
    unfold y at gap
    have hn (x : ℤ_[p]) : ‖algebraMap ℤ_[p] (OBar p) x‖ = ‖x‖ := by
      change ‖algebraMap ℚ_[p] (Qpbar p) (x : ℚ_[p])‖ = _
      rw [norm_algebraMap']
      rfl
    rw [GR.gap_map, hn] at gap
    exact gap
  · intro i q hq
    obtain ⟨a, a', _, _, _, hit⟩ := (b.sample i).dia q hq
    exact ⟨a, a', hit⟩

end OAI.NumberTheory.Transcendence.Modularity.Volume
