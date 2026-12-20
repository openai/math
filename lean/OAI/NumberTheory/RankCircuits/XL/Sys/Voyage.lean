module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Launch
public import OAI.NumberTheory.RankCircuits.XL.Sys.Shore
public import OAI.NumberTheory.RankCircuits.XL.Sys.Bay
public import OAI.NumberTheory.RankCircuits.XL.Gal.Frames
public import OAI.NumberTheory.RankCircuits.XL.Gal.Inertia
public import OAI.NumberTheory.RankCircuits.XL.Sys.Heel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes}

/-- Settings fixed for one run of patching. -/
structure Voyage (b : Bay p) (goal : GRep p) (N : ℕ) where
  launch : Launch b.seed goal N
  adequate : b.anchor.bar.Adequate
  mild : b.anchor.bar.Mild
  Z : b.packets
  source : Z.Fits b.seed
  Y : b.packets
  target : Y.Fits goal
  S : Finset Primes
  mem : p ∈ S
  level (q) : q ∉ S → N.factorization q.val = 0
  good (q) : q ∉ S → Y.Ur q

lemma Launch.voyage {seed goal : GRep p} {N} (h : Launch seed goal N) :
    ∃ b : Bay p, b.seed = seed ∧ Nonempty (Voyage b goal N) := by
  obtain ⟨a,f⟩ := GRes.exists_anchor goal.bar h.three_le h.adequate.irred
  obtain ⟨Z,fz⟩ := f.packet seed h.same
  obtain ⟨Y,fy⟩ := f.packet goal rfl
  let b : Bay p := ⟨a,seed,fun g => by rw [f.tr,h.same]⟩
  have hs := (eventually_cofinite_ne p).and ((large_not_dvd h.level.ne').and h.good)
  have fin : Set.Finite {q : Primes | ¬(q ≠ p ∧ (¬q.val ∣ N) ∧ goal.Ur q)} := hs
  let S := fin.toFinset
  have ok q (nq : q ∉ S) : q ≠ p ∧ (¬q.val ∣ N) ∧ goal.Ur q := by
    simpa [S] using nq

  exact ⟨b, rfl, ⟨⟨h,f.adequate.mpr h.adequate,f.mild.mpr h.mild,Z,fz,Y,fy,S,
    by simp [S], fun q hq => Nat.factorization_eq_zero_of_not_dvd (ok q hq).2.1,
    fun q hq => (fy.ur q).mpr (ok q hq).2.2⟩⟩⟩

namespace Voyage

variable {b : Bay p} {goal N} (v : Voyage b goal N) {q : Primes}

open scoped Classical
def R := v.S.filter (fun q => q ≠ p ∧ b.anchor.bar.Ur q)

lemma mem_R : q ∈ v.R ↔ q ∈ v.S ∧ q ≠ p ∧ b.anchor.bar.Ur q := Finset.mem_filter

lemma laws [Inertia] (hq : q ≠ p) : LodeLaw (b.anchor.bar.here q) :=
  Inertia.laws b.anchor.three_le hq _

lemma zone [Inertia] : Zone b.anchor v.S v.R where
  prime := v.launch.prime
  adequate := v.adequate
  mem := v.mem
  outside _ h := (v.good _ h).res
  sub _ h := (v.mem_R.mp h).1
  notMem h := (v.mem_R.mp h).2.1 rfl
  switch _ h := (v.mem_R.mp h).2.2
  fixed q hs hr qp hi := hr (v.mem_R.mpr ⟨hs,qp, (laws qp).scalar (v.mild q qp) hi⟩)

open scoped Classical in
def sites (W : b.packets) := v.R.filter (fun q => ¬W.Ur q)

abbrev sourceU := v.sites v.Z
abbrev targetU := v.sites v.Y

lemma sites_sub (W : b.packets) : v.sites W ⊆ v.R := Finset.filter_subset ..

lemma endpt [Inertia] (W : b.packets) (h : W.Solid) :
    Endpt v.R W (v.sites W) where
  sub := v.sites_sub _
  st q hq := by
    obtain ⟨hr,nu⟩ := Finset.mem_filter.mp hq
    obtain ⟨-,qp,ru⟩ := v.mem_R.mp hr
    exact ((laws qp).endpoints (W.here q) (h.here q) (v.mild q qp) ru).resolve_left nu
  ur _ hr hn := by_contra fun nn => hn (Finset.mem_filter.mpr ⟨hr,nn⟩)
  solid _ := h

lemma source_end [Inertia] : Endpt v.R v.Z v.sourceU :=
  v.endpt _ v.source.solid

lemma target_end [Inertia] : Endpt v.R v.Y v.targetU :=
  v.endpt _ v.target.solid

lemma source_finite (hp : p.val = 3) (qp : q ≠ p) : v.Z.FiniteAt q :=
  (v.source.finiteAt q).mpr (v.launch.finite hp q qp)

lemma source_empty [Inertia] (hp : p.val = 3) : v.sourceU = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hr,nu⟩ := Finset.mem_filter.mp hq
  obtain ⟨-,qp,ru⟩ := v.mem_R.mp hr
  exact nu ((laws qp).solid_ur _ (v.source.solid.here q) ru (v.source_finite hp qp))

def locked := v.S.filter (fun q => q ∉ v.R ∧ q ≠ p)

lemma mem_locked : q ∈ v.locked ↔ q ∈ v.S ∧ q ∉ v.R ∧ q ≠ p := Finset.mem_filter

lemma away (hq : q ∈ v.locked) : q ≠ p := (v.mem_locked.mp hq).2.2

lemma nonscalar [Inertia] (hq : q ∈ v.locked) : ¬ b.anchor.bar.ScalarI q :=
  let h := v.mem_locked.mp hq
  v.zone.fixed _ h.1 h.2.1 h.2.2

/-- At p=3, the tame slots among non-scalar residual-inertia primes. -/
def slots := v.locked.filter (fun q => p.val = 3 ∧ b.anchor.bar.Tame q)

lemma mem_slots : q ∈ v.slots ↔ q ∈ v.locked ∧ p.val = 3 ∧ b.anchor.bar.Tame q :=
  Finset.mem_filter

/-- Away level, before choosing Iwahoris. -/
def L : Level :=
  fun q => if q ∈ v.locked then pool q (if q ∈ v.slots then 1 else N.factorization q.val) else ⊤

lemma slot_pool (hq : q ∈ v.slots) : v.L q = pool q 1 := by
  simp [L,hq,(v.mem_slots.mp hq).1]

lemma outside (hq : q ∉ v.S) : v.L q = ⊤ := by simp [L,v.mem_locked,hq]

lemma clear (hq : q ∈ v.R) : v.L q = ⊤ := by simp [L,v.mem_locked,hq]

lemma stock : Stock v.L := by
  refine ⟨⟨fun q => ?_,v.S.finite_toSet.eventually_cofinite_notMem.mono (fun _ => v.outside)⟩,
    fun q => ?_⟩
  · unfold L; split
    · exact open_pool ..
    · exact isOpen_univ
  · unfold L; split
    · exact center_le_pool ..
    · exact le_top

lemma shore [Inertia] : Shore p v.S v.R v.L :=
  ⟨v.mem,v.zone.sub,v.zone.notMem,v.stock,fun _ => v.clear,fun _ => v.outside⟩

variable [Inertia]

lemma slot_bound (hq : q ∈ v.slots) : N.factorization q.val ≤ 2 := by
  obtain ⟨locked,hp,tame⟩ := v.mem_slots.mp hq
  have qp := v.away locked
  exact v.launch.tame_bound hp q qp ((v.source.tame q).mp ((laws qp).tame _ tame))

lemma st_bound (hq : q ∈ v.sourceU) : N.factorization q.val ≤ 1 := by
  rcases v.zone.prime with hp|hp
  · simp [v.source_empty hp] at hq
  have qp := v.shore.ne (v.source_end.sub hq)
  obtain ⟨s,ep,_⟩ := (v.source_end.st q hq).1
  exact v.launch.inv_bound hp q qp ((v.source.hasInv q).mp ((laws qp).two_inv _ ep))

lemma free_bound (qp : q ≠ p) (nl : q ∉ v.locked) (nu : q ∉ v.sourceU) :
    N.factorization q.val = 0 := by
  by_cases hs : q ∈ v.S
  · have hr := by_contra fun nr => nl (v.mem_locked.mpr ⟨hs,nr,qp⟩)
    exact v.launch.good_bound q qp ((v.source.ur q).mp (v.source_end.ur q hr nu))
  exact v.level q hs

lemma heel_fixed {X : Type*} [MulAction GA X] {x : X} (c : Centered x) {e : ℕ}
    (hx : Fixed (Level.gamma0 (N * p.val ^ e)) x) :
    Fixed (blank p (rim v.sourceU v.L)) (heel v.slots • x) := by
  apply fixed_blank.mpr
  intro q qp
  have fx := hx q
  rw [gamma0_ne qp _ _ v.launch.level] at fx

  by_cases locked : q ∈ v.locked
  · have nu : q ∉ v.sourceU := fun hu => (v.mem_locked.mp locked).2.1 (v.source_end.sub hu)
    rw [rim_out nu]
    by_cases slot : q ∈ v.slots
    · rw [v.slot_pool slot]
      exact heel_shift slot c (fx.mono (flag_anti _ (v.slot_bound slot)))
    rw [L, ite_eq_left locked, ite_eq_right slot]
    exact heel_same slot (flag_to_pool c fx)
  have ns : q ∉ v.slots := fun slot => locked (v.mem_slots.mp slot).1
  refine heel_same ns ?_
  by_cases u : q ∈ v.sourceU
  · rw [rim_in u]
    exact fx.mono (flag_anti _ (v.st_bound u))
  · rw [v.free_bound qp locked u, flag_zero] at fx
    exact fx.mono le_top
