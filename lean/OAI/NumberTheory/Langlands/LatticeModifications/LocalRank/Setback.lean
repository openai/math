module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.JetCap

/-!
# The upper bound in native coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter FieldSetup
open scoped _root_.Topology

section
variable {Leg : Type} {c : ClockData Leg} {l : List Leg} {p δ : ℝ}
    {z v : c.Osc → ℝ}

lemma Depths.perturb (h : Depths p l z) (hv : c.Drop p (ClockData.Earlier l) δ v) :
    c.Drop p (ClockData.Earlier l) δ (z + v) := by
  refine ⟨fun i => ?_, fun {i j} hij u v => ?_, fun i j u v => ?_⟩
  · simp only [Pi.add_apply]
    linarith [h.pos i, hv.pos i]
  · simp only [Pi.add_apply]
    linarith [h.leg hij u v, hv.leg hij u v]
  · simp only [Pi.add_apply]
    linarith [h.cut i j u v, hv.cut i j u v]

lemma exists_drop (hl : l.Nodup) (hp : 2 ≤ p) (cost : ℝ) :
    ∃ v, c.Drop p (ClockData.Earlier l) cost v := by
  classical
  have hidx : l.Pairwise (fun i j => l.idxOf i < l.idxOf j) := by
    simp [List.pairwise_iff_getElem, hl.idxOf_getElem]
  let v (i : c.Panel) := (2 : ℝ) * l.length + 2 -
    (Sum.elim (fun j => l.idxOf j) (fun _ => 0) i : ℕ)
  have lower (i) : (l.length : ℝ) + 2 ≤ v i := by
    have : Sum.elim (fun j => l.idxOf j) (fun _ => 0) i ≤ l.length := by
      cases i with
      | inl => exact List.idxOf_le_length
      | inr => exact Nat.zero_le _
    unfold v
    linarith [(Nat.cast_le (α := ℝ)).mpr this]
  have d : c.Drop p (ClockData.Earlier l) (1/2) (fun i => v i.1) := by
    refine ⟨fun i => ?_, fun {i j} hij _ _ => ?_, fun i j _ _ => ?_⟩
    · linarith [lower i.1]
    · have : (l.idxOf i : ℝ) + 1 ≤ l.idxOf j := by exact_mod_cast hij.apply hidx
      simp only [v, Sum.elim_inl]
      linarith
    · have up : v (.inl j) ≤ 2 * l.length + 2 := sub_le_self _ (by positivity)
      nlinarith [lower (.inl i)]
  exact ⟨_, (d.smul (show 0 < 2 * max cost 1 by positivity)).mono_margin (by
    linarith [le_max_left cost 1])⟩

end

namespace Bouquet

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}

lemma eventually_start (hb : b.Ready U A) :
    ∀ᶠ t in atTop, b.Start A t := by
  simp only [Start, Filter.eventually_and, Filter.eventually_all_finset]
  refine ⟨eventually_ge_atTop _, fun k hk => ?_⟩
  obtain ⟨v,hv⟩ := exists_drop (c := S.clock) (p := p)
    ((y k).nodup (b.slot k).side) (by exact_mod_cast p.prop.two_le) (r.v0.tariff k)
  have h : ∀ᶠ t in atTop, v ≤ t • (b.slot k).z :=
    eventually_all.mpr fun i => (eventually_ge_atTop _).mono fun (t : ℝ) =>
      (div_le_iff₀ ((hb _ hk).depths.pos i)).mp
  exact h.mono fun _ h _ => ⟨_, hv, h⟩

abbrev Indices (b : Bouquet r) (A : Badges) :=
  (k : A.slots) → Fin (b.slot k).count × Bool

def outer (b : Bouquet r) (A : Badges) (base : A.slots → S.clock.Osc → ℝ)
    (a : b.Indices A) : Stand r.v A.slots where
  atSlot k := {
    reading := fun _ => (b.slot k).side
    base := base k
    mask := ((b.slot k).mask (a k).1).piece (a k).2
    root := fun i => (b.slot k).root i (a k).1 }

variable {base : A.slots → S.clock.Osc → ℝ}

lemma sum_area_outer (b : Bouquet r) (A : Badges) (base) :
    ∑ a, (b.outer A base a).area = b.area A := by
  rw [area, ← Finset.prod_attach]
  refine (Fintype.prod_sum (fun (k : A.slots) (i : Fin _ × Bool) =>
    (Offset.Haar S.n F S.b).real (((b.slot k).mask i.1).piece i.2))).symm.trans ?_
  refine Finset.prod_congr rfl (fun k _ => ?_)
  simp [Bunch.area, Fintype.sum_prod_type, Patch.area_false, Patch.area_true]

lemma piece_interior {a : b.Indices A} (h : (b.outer A base a).area ≠ 0)
    (k : A.slots) :
    (((b.slot k).mask (a k).1).piece (a k).2 : Set (Offset S.n F)) ⊆ (b.slot k).mask (a k).1 := by
  cases e : (a k).2
  · exact interior_subset
  exfalso
  refine h (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
  rw [← Patch.area_true ((b.slot k).mask (a k).1), ← e]
  rfl

lemma wing_outer (hb : b.Ready U A) (a : b.Indices A) :
    b.z A ∈ Crystal.wing (b.outer A base a).cone := by
  choose v hv using fun k : A.slots => exists_drop (c := S.clock) (p := p)
    ((y k).nodup (b.slot k).side) (by exact_mod_cast p.prop.two_le) 0
  let f (t : ℝ) := b.z A + t • Function.uncurry v
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (b.z A)) := by
    simpa [f, ContinuousWithinAt] using (show Continuous f by unfold f; fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0)
  refine ⟨mem_closure_of_tendsto ht ?_, fun i => (hb _ i.1.2).depths.pos _⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro k
  change S.clock.Drop p (ClockData.Earlier ((y k).order (b.slot k).side)) 0
    ((b.slot k).z + t • v k)
  exact (hb _ k.2).depths.perturb (by simpa using (hv k).smul ht)

lemma exists_base (hb : b.Ready U A) {start : ℝ} (hs : b.Start A start) :
    ∃ base, (∀ a, (b.outer A base a).Good U r.v0.tariff) ∧
    ∀ k : A.slots, base k ≤ start • (b.slot k).z := by
  have (k : A.slots) : ∃ v,
      (((y k).Ordinary ∧ v = 0) ∨
         (y k).Clear (fun _ => (b.slot k).side) p (r.v0.tariff k) v) ∧
      v ≤ start • (b.slot k).z := by
    by_cases h : (y k).Ordinary
    · exact ⟨0, .inl ⟨h,rfl⟩, fun i => mul_nonneg hs.1 ((hb _ k.2).depths.pos _).le⟩
    obtain ⟨v,hv,w⟩ := hs.2 _ k.2 h
    exact ⟨v,.inr hv,w⟩
  choose base h hle using this
  refine ⟨base, fun a k => ⟨h k, ?_⟩, hle⟩
  obtain ⟨n, _, -, h⟩ := (hb _ k.2).centered
  refine ⟨n, ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨x,hx,t,-⟩ := hi (a k).1
  exact ⟨x,hx,t⟩

lemma staffed_outer (hb : b.Ready U A) (a : b.Indices A) :
    (b.outer A base a).Staffed r A U :=
  ⟨rfl, fun k => ⟨_, (hb _ k.2).fast, .inl ⟨_, .inl rfl, rfl⟩⟩⟩

lemma exists_outer {start : ℝ} (hle : ∀ k, base k ≤ start • (b.slot k).z)
    {i : I} {t : ℝ} {pin : Bool} {x} (hx : x ∈ b.domain A (start+t) pin i) :
    ∃ a, ⟨i,x⟩ ∈ (b.outer A base a).jobs r A 1 (t • b.z A) := by
  choose a y hy hs g hg e using (fun k => (hx.2 k).1)
  choose t ht using (fun k => Patch.cover _ (hg k))
  refine ⟨fun k => (a k,t k),hx.1,fun k _ =>
    ⟨_,hy k,(y k).antitone_shell ?_ (hs k),_,ht k,e k⟩⟩
  rw [Pi.one_apply, one_smul, add_smul]
  exact add_le_add (hle _) le_rfl

lemma ray_upper (hb : b.Ready U A) {start : ℝ} (hs : b.Start A start)
    {X : Type*} [Lattice X] [Ranked X] [Lowers X] [OrderBot X]
    (D : OrderSheet U (r.poses A) X) (v : Viewport U) (hv : v.width = 1)
    (hu : ∀ s : Stand r.v A.slots, s.Good U r.v0.tariff →
      s.Staffed r A U → s.Upper r A v D.surface)
    {j : ℝ} (hj : 0 < j) (times : Finset ℝ) (ht : ∀ t ∈ times, 0 < t)
    (price : (Σ i, r.poses A i) → ℝ) (ok : D.Files price)
    (hp : ∀ᶠ x in U.sites (r.poses A), 0 < price x →
      ∃ t ∈ times, x.2 ∈ b.domain A (start+t) false x.1 ∧ price x ≤ t*j)
    {w : ℝ} (hw : 0 ≤ w) :
    rk (D.take price) - rk (D.take (fun x => price x - w)) ≤ w * b.simplex A j := by
  obtain ⟨base, h, hle⟩ := exists_base hb hs
  rw [simplex, ← sum_area_outer b A base]
  refine cap_bound D v _ (fun a => hu _ (h a) (staffed_outer hb a))
    (wing_outer hb) hj times ht price ok ?_ hw
  rw [hv]
  filter_upwards [hp] with x hx
  intro p
  obtain ⟨t, ht, hx, w⟩ := hx p
  obtain ⟨a, ha⟩ := exists_outer hle hx
  exact ⟨t, ht, a, ha, w⟩

end Bouquet
end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
