module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rule
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Run
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Traversing a ridge at fixed Swell marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

lemma white_add {F : Face} {x w : Qty} (h : F.White x) (s : F.supports w) (n : 0 ≤ w) :
    F.White (x+w) where
  supports := h.supports.add s
  nonneg := add_nonneg h.nonneg n
  positive r hr := (h.positive r hr).imp fun _ p => add_pos_of_pos_of_nonneg p (n _)

variable {I : Type} {M : Machine I} {n : ℕ}
variable {s : Station I} {φ : Flight M n} {m : I → Marker} {a : Batch M.N}
variable {x w : Qty} {y : I → Qty} {c : ℝ}

lemma bottom_zero : level (⊥ : Vtx n) = 0 := by
  change level (fun _ : Fin n => false) = _
  simp [level]

lemma Exit.one (e : Exit n) : level e.1 = 1 :=
  e.2.level.trans (by rw [bottom_zero])

section
variable (h : φ.Valid s w)
include h

lemma stepped_nonneg (v : Vtx n) : 0 ≤ level v • w :=
  nsmul_nonneg h.setup.nonneg _

lemma stepped_support (v : Vtx n) : s.F.supports (level v • w) := by
  have p : s.F.supports w := h.setup.approaches.supports
  intro c hc
  simp [p c hc]

lemma stepped_width (v : Vtx n) :
    ∀ᶠ i in s.U.f, (fill φ.Y v i).width = level v • w := by
  have ev : ∀ᶠ i in s.U.f, ∀ j, (φ.Y j i).width = w :=
    eventually_all.mpr h.setup.pay
  filter_upwards [ev, h.setup.disj] with i hi d
  funext c
  rw [Tokens.width, fill, Finset.sum_biUnion]
  swap
  · exact fun _ _ _ _ ne => d ne
  change ∑ j ∈ _, (φ.Y j i).width c = _
  simp [hi, level]

lemma stepped_load (v : Vtx n) :
    ∀ᶠ i in s.U.f, φ.load v i = Batch.word (fill φ.Y v) φ.ped i :=
  h.gain.mono fun i hi => congrArg (fun g => Pkt.atom g (φ.ped i)) (hi v)

lemma stepped_weight (v : Vtx n) : ∀ᶠ i in s.U.f, weight M (φ.load v) i = 1 := by
  filter_upwards [h.setup.rank, stepped_load h v] with i hi e
  exact (congrArg (fun p : Pkt _ Grade =>
    ∑ j, (M.bench i).rank (p.term j).aux) e).trans ((weight_word ..).trans hi)

lemma stepped_word (v : Vtx n) :
    ∀ᶠ i in s.U.f, ∀ j, word ((φ.load v i).term j) = fill φ.Y v i :=
  h.gain.mono fun _ hi _ => word_of (hi v).symm

lemma stepped_use (v : Vtx n) :
    ∀ᶠ i in s.U.f, (φ.load v).use i ⊆ φ.all i :=
  (stepped_word h v).mono fun i hi => Batch.use_subset _ i fun j => by
    rw [hi j]; exact φ.fill_sub _ _

lemma stepped_parcel (v : Vtx n) :
    FreeParcel s ⟨φ.load v, fare I (level v • w) ()⟩ := by
  have u := h.setup.usage.mono (stepped_use h v)
  refine ⟨⟨Approaches.const (stepped_support h v), u.toAllowed, ?_⟩,
    u, 1, (stepped_weight h v).mono fun _ hi => hi.le⟩
  filter_upwards [h.gain, stepped_word h v, stepped_width h v] with i g e t j
  dsimp
  rw [e j]
  exact ⟨(g v).symm, t⟩

lemma swell (ha : Swell M s x a y m c) (f : Fits s φ m a) (v : Vtx n) :
    Swell M s (x + level v • w) (a.mul (φ.load v)) (fun i => y i + level v • w) m c := by
  refine ⟨?_, white_add ha.white (stepped_support h v) (stepped_nonneg h v), ?_⟩
  · refine ha.marked.mul (stepped_parcel h v) ?_ (f.before.mono (stepped_use h v))
    exact (f.apart.and (stepped_use h v)).mono fun i hi => hi.1.mono_right hi.2
  · apply ha.mass.congr'
    filter_upwards [stepped_weight h v] with i hi
    rw [weight_mul, hi, mul_one]

lemma swell_bottom (ha : Swell M s x a y m c) (f : Fits s φ m a) :
    Swell M s x (a.mul (φ.load ⊥)) y m c := by
  simpa [bottom_zero] using swell h ha f ⊥

lemma swell_exit (ha : Swell M s x a y m c) (f : Fits s φ m a) (e : Exit n) :
    Swell M s (x+w) (a.mul (φ.load e.1)) (fun i => y i + w) m c := by
  simpa [e.one] using swell h ha f e.1

lemma fits_stepped {k} {ψ : Flight M k} (ha : Swell M s x a y m c)
    (f : Fits s ψ m a) (d : apartFrom s φ.all ψ.all) (v : Vtx n) :
    Fits s ψ m (a.mul (φ.load v)) := by
  refine ⟨?_, f.before⟩
  have sub := ha.marked.clean.use_mul (stepped_parcel h v).clean
  filter_upwards [sub, stepped_use h v, f.apart, d] with i hi hv f d
  exact (Finset.disjoint_union_left.mpr ⟨f, d.mono_left hv⟩).mono_left hi

end

lemma spare (ha : Swell M s x a y m c) : RoleSpare s.U a.use :=
  ha.marked.regular.spare

lemma terms (ha : Swell M s x a y m c) (hc : c ≠ 0) :
    ∀ᶠ i in s.U.f, Nonempty (a i).idx := by
  filter_upwards [ha.mass.eventually (eventually_ne_nhds hc)] with i hi
  by_contra he
  have := not_nonempty_iff.mp he
  exact hi (by simp [weight])

lemma Soon.fits (e : Soon s φ) (inh : s.F.Nonempty)
    (ha : Swell M s x a y m c) (hc : c ≠ 0)
    (d : apartFrom s a.use φ.all) : Fits s φ m a := by
  refine ⟨d, ?_⟩
  filter_upwards [e, ha.marked.badge, terms ha hc, ha.marked.allowed.valid] with i hi b t ok
  obtain ⟨j⟩ := t
  exact hi (m i) (((b.1 j).subset.trans (a.subset_use i j)).trans ok) (b.2.2 inh)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
