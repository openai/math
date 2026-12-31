module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Mine
public import OAI.NumberTheory.Langlands.LatticeModifications.Patrician

/-!
Billing gallery receipts at a trip. Pigment limit, Patrician exposure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open Filter KH Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {w : Dose o l} {g : Rise l Unit} {j : ℕ}
  {H : Legend.Patch l} {a : District g} {D : Daylight S}
  {K : Set S.clock.Color} {f : Face} {q b : ℚ}

namespace Tested

variable (test : Tested a K f j q b w)
include test

omit [VelocityKit] [Serre.Available]

lemma slots : w.A.slots = {j} :=
  slots_badges test.on test.tier test.pos test.host.slots

lemma slot : j ∈ f.slots :=
  test.host.slots.symm ▸ Finset.mem_singleton_self _

lemma pinned : Pinned g w.t j :=
  pinned_limit test.host.pins test.climate test.slot

lemma color {m} (hm : m ∈ w.A) : w.t.sched.color m.col ∈ K :=
  test.host.belt.1.isClosed.mem_of_tendsto (test.climate.colors _ (test.on.col hm))
    (test.host.colors.mono fun _ h => h _ (test.on.col hm))

lemma nonempty : w.A.Nonempty := nonempty_badges test.tier test.pos

lemma room :
    (2:ℝ)*b ≤ ((8*a.rate K : ℚ):ℝ) * w.qty := by
  have sum : 0 ≤ w.qty := Finset.sum_nonneg fun m _ => by exact_mod_cast m.pos.le
  rw [show ((8*a.rate K : ℚ):ℝ) = 2*((4*a.rate K : ℚ):ℝ) by push_cast; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((qty_bound test.on test.tier).trans
    (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr test.cap) sum)) (by norm_num)
lemma steady : w.Steady :=
  test.climate.pigment test.on.face

lemma legal : w.r.Valid w.U w.A := test.climate.valid test.on

lemma pos' : 0 < (b:ℝ) := Rat.cast_pos.mpr test.pos

end Tested

namespace District.Shows

variable {P : Province l} {u : Gallery P} (h : a.Shows H u) (k : Belt g K)

section
omit [VelocityKit] [Serre.Available]
include h k

lemma fluid : Fluid a := (h.pays k 1).cont

abbrev bill (n : ℕ+) : Bill a where
  P := P
  D := (a.site u n).D
  e := u.fee n
  dp := (h.pays k n).pos
  range := (h.pays k n).bounds
  reads := h.reads n

lemma deep : Filigree.deep (Set.range (h.bill k)) := by
  intro d
  obtain ⟨n,pos,gt⟩ : ∃ n : ℕ, 0 < n ∧ d / u.step < n := by
    obtain ⟨n,gt⟩ := exists_nat_gt (max 0 (d / u.step))
    exact ⟨n, by exact_mod_cast (max_lt_iff.mp gt).1, (max_lt_iff.mp gt).2⟩
  exact ⟨h.bill k ⟨n,pos⟩,Set.mem_range_self _,(div_lt_iff₀ h.step).mp gt⟩
end

lemma exact_price (test : Tested a K f j q b w) (pat : o.Patrician H) (t : Trip w g j)
    (e) (he : e ∈ Set.range (h.bill k))
    (y) (hy : y ∈ Set.Icc 0 (2*(b:ℝ))) :
    rk (t.delta e y) = e.D * a.price w.hue y := by
  obtain ⟨n,rfl⟩ := he
  have := test.ci
  have p := h.pays k n
  have live := p.live_pigment h.honest.sound w.t.sched test.nonempty
    (fun _ => test.color) ⟨hy.1,hy.2.trans test.room⟩
  rw [t.delta_eq]
  exact (pat test.slots (test.climate.mono test.on.face)
    ⟨Finset.Subset.refl _,test.on.flight⟩ (test.fits.mono test.on.face)
    t.valid (h.openAt _ _ test.pinned)
    (fun x => mul_nonneg hy.1 (p.bounds x).1)
    live.weak t.width).trans (p.pay ..)

end District.Shows

omit [VelocityKit] [Serre.Available]

omit [GenericKit] in
private lemma majorant {X J : Type} [TopologicalSpace X] {K : Set X} (k : IsCompact K)
    (f : Bool → X → J → ℝ) (hf : ∀ s, Continuous (f s)) (C : ℝ) :
    ∃ Q : J → ℝ,
      ∀ (A : Badges), qty A ≤ C →
      ∀ (x : Badge → X), (∀ m ∈ A, x m ∈ K) →
      ∀ (s : Badge → Bool) (i : J) (p : Badge → ℝ),
        (∀ m ∈ A, p m = 0 ∨ p m = m.q * f (s m) (x m) i) →
        |∑ m ∈ A, p m| ≤ Q i := by
  have h (s i) : Continuous (fun x => |f s x i|) :=
    ((continuous_apply i).comp (hf s)).abs
  choose b hb using fun s i => (k.image (h s i)).bddAbove
  let R i := max 0 (max (b true i) (b false i))
  refine ⟨fun i => C * R i, fun A q x hx s i p hp =>
    (Finset.abs_sum_le_sum_abs ..).trans ?_⟩
  have rp : 0 ≤ R i := le_max_left ..
  refine le_trans ?_ (mul_le_mul_of_nonneg_right q rp)
  rw [qty,Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  have pos := (Rat.cast_pos (K := ℝ)).mpr m.pos
  rcases hp m hm with zero|eq
  · rw [zero,abs_zero]
    exact mul_nonneg pos.le rp
  · rw [eq,abs_mul,abs_of_pos pos]
    refine mul_le_mul_of_nonneg_left
      ((hb (s m) i ⟨_,hx m hm,rfl⟩).trans ?_) pos.le
    cases s m <;> simp [R]

lemma palette (k : Belt g K) (C : ℝ) (a : District g) :
    ∃ P L, IsCompact P ∧
      ∀ {w : Dose o l} {f j q b}, Tested a K f j q b w → w.qty ≤ C →
        w.hue ∈ P ∧ Gale.level w.votes < L := by
  obtain ⟨Q,ink⟩ := majorant k.1 S.clock.ink S.clock.continuous_ink C
  obtain ⟨R,vote⟩ := majorant k.1 (fun _ x i =>
      WorkerSet.width ⊤ * S.clock.vote x i)
    (fun _ => continuous_pi fun _ =>
      continuous_const.mul ((continuous_apply _).comp S.clock.continuous_vote)) C
  let L := ∑ _ : Bool, ∑ i, R i * Gale.size S i
  refine ⟨Set.Icc (-Q) Q, L+1, isCompact_Icc, ?_⟩
  intro w f j q b test qty
  constructor
  · have bound (i) : |w.hue i| ≤ Q i := by
      simp only [Dose.hue, Schedule.pigment, Finset.sum_apply]
      exact ink w.A qty _ (fun _ => test.color) _ i _ (fun _ _ => Or.inr rfl)
    exact ⟨fun i => (abs_le.mp (bound i)).1,fun i => (abs_le.mp (bound i)).2⟩
  · refine lt_of_le_of_lt ?_ (lt_add_one L)
    unfold Gale.level
    have uniq : Unique (↥(w.A.slots)) := by rw [test.slots]; infer_instance
    rw [Fintype.sum_unique]
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold Dose.votes Station.votes
    refine vote w.A qty _ (fun _ => test.color) (fun _ => true) i _ ?_

    intro m _
    split
    · exact Or.inr (mul_assoc ..)
    · exact Or.inl rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
