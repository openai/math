module
public import OAI.NumberTheory.ShaFiniteness.Jets.Track
public import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Record

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial

variable {p : Nat.Primes} {I : Type*} {K : Amb} {e : ℂ ≃+* Cp p}
  {Y : I → ℂ[X]} {z : I → ℂ} {k : ℕ}

local notation "v" => World.v (World.fin e)

/-- Tuples interpolable by one integral polynomial at the node centers. -/
def terms (K : Amb) (e : ℂ ≃+* Cp p) (z : I → ℂ) : Subring (I → ℂ) where
  carrier := {x | ∃ f ∈ polys (slice K e), ∀ i, x i = f.eval (z i)}
  add_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨_, add_mem hf hg, by simp [ha, hb]⟩
  mul_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨_, mul_mem hf hg, by simp [ha, hb]⟩
  neg_mem' := by
    rintro a ⟨f, hf, ha⟩
    exact ⟨_, neg_mem hf, by simp [ha]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  one_mem' := ⟨1, one_mem _, by simp⟩

lemma terms_const {a : ℂ} (ha : a ∈ slice K e) :
    (fun _ ↦ a) ∈ terms K e z :=
  ⟨_, polys.c ha, by simp⟩

lemma terms_eval (hz : ∀ i, z i ∈ slice K e) {x : I → ℂ} (hx : x ∈ terms K e z)
    (i : I) : x i ∈ slice K e := by
  obtain ⟨_, hf, h⟩ := hx
  rw [h]
  exact polys.eval hf (hz i)

lemma terms_unit [Finite I] (hz : ∀ i, z i ∈ slice K e)
    (x : terms K e z) (hx : ∀ i, v (x.val i) = 1) : IsUnit x := by
  classical
  have h (s : Finset I) : ∃ y ∈ terms K e z, ∀ i ∈ s, x.val i * y i = 1 := by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      let c := (x.val j)⁻¹
      have hc : c ∈ slice K e := by
        refine ⟨K.inv_mem (terms_eval hz x.property j).1, ?_⟩
        change v ((x.val j)⁻¹) ≤ 1
        rw [map_inv₀, hx, inv_one]
      refine ⟨_, add_mem hy
        (mul_mem (sub_mem (one_mem _) (mul_mem x.property hy)) (terms_const hc)), ?_⟩
      rw [Finset.forall_mem_insert]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
      constructor
      · have h' : x.val j * c = 1 := mul_inv_cancel₀ ((v).pos_iff.mp (by rw [hx]; exact one_pos))
        linear_combination (1 - x.val j * y j) * h'
      · intro i hi
        simp [hy' i hi]
  letI := Fintype.ofFinite I
  obtain ⟨y, hy, hy'⟩ := h Finset.univ
  exact IsUnit.of_mul_eq_one ⟨y, hy⟩ (Subtype.ext (funext fun i ↦ hy' i (Finset.mem_univ i)))

/-- Ring of records at length `k`. -/
def cuts (K : Amb) (e : ℂ ≃+* Cp p) (Y : I → ℂ[X]) (k : ℕ) :
    Subring (I → Jet k ℂ) where
  carrier := {x | Record K e Y x}
  add_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨_, add_mem hf hg, by simp [ha, hb]⟩
  mul_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨_, mul_mem hf hg, by simp [ha, hb]⟩
  neg_mem' := by
    rintro a ⟨f, hf, ha⟩
    exact ⟨_, neg_mem hf, by simp [ha]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  one_mem' := ⟨1, one_mem _, by simp⟩

lemma cuts_const {a : ℂ} (ha : a ∈ slice K e) :
    (fun _ ↦ Jet.con k a) ∈ cuts K e Y k :=
  ⟨_, polys.c ha, by simp⟩

/-- Centers for a family of nodes. -/
def tip (Y : I → ℂ[X]) (i : I) : ℂ := (Y i).eval 0

lemma tip_mem (hy : ∀ i, Y i ∈ polys (slice K e)) (i) :
    tip Y i ∈ slice K e :=
  polys.eval (hy i) (zero_mem _)

variable [NeZero k]

private lemma augment_trunc (f : ℂ[X]) (i : I) :
    Jet.augmentation k (Jet.trunc k (f.comp (Y i))) = f.eval (tip Y i) := by
  rw [Jet.augmentation_eq, Jet.cf_trunc, Fin.val_zero, coeff_zero_eq_eval_zero, eval_comp]
  rfl

lemma cuts_aug {x : I → Jet k ℂ} (hx : x ∈ cuts K e Y k) :
    (fun i ↦ Jet.augmentation k (x i)) ∈ terms K e (tip Y) := by
  obtain ⟨f, hf, h⟩ := hx
  exact ⟨f, hf, fun i ↦ by dsimp only; rw [h, augment_trunc]⟩

lemma terms_lift {x : I → ℂ} (hx : x ∈ terms K e (tip Y)) :
    ∃ y ∈ cuts K e Y k, ∀ i, Jet.augmentation k (y i) = x i := by
  obtain ⟨f, hf, h⟩ := hx
  exact ⟨_, ⟨f, hf, fun _ ↦ rfl⟩, fun i ↦ by rw [h, augment_trunc]⟩

private lemma cuts_nil (x : cuts K e Y k) (hx : ∀ i, Jet.augmentation k (x.val i) = 0) :
    IsNilpotent x := by
  refine ⟨k, Subtype.ext (funext fun i ↦ ?_)⟩
  simp only [Subring.coe_pow, Pi.pow_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  exact Jet.pow_nil (Jet.ind_dvd.mpr (by rw [← Jet.augmentation_eq, hx]))

lemma cuts_unit [Finite I] (hy : ∀ i, Y i ∈ polys (slice K e))
    (x : cuts K e Y k) (hx : ∀ i, v (Jet.augmentation k (x.val i)) = 1) :
    IsUnit x := by
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp
    (terms_unit (tip_mem hy) ⟨_, cuts_aug x.property⟩ hx)
  obtain ⟨y, hy, hy'⟩ := terms_lift (k := k) r.property
  let q : cuts K e Y k := ⟨y, hy⟩
  have hn : IsNilpotent (x * q - 1) := cuts_nil _ fun i ↦ by
    change Jet.augmentation k (x.val i * y i - 1) = 0
    rw [map_sub, map_mul, map_one, hy', sub_eq_zero]
    exact congrArg (fun z ↦ z.val i) hr
  have h : IsUnit (x * q) := by
    simpa using hn.isUnit_add_left_of_commute isUnit_one (Commute.all ..)
  exact (IsUnit.mul_iff.mp h).1

/-- If a matrix is recorded forward and has unit determinant at every
center, then its inverse is recorded too. -/
lemma inverse [Finite I] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : I → Matrix ι ι (Jet k ℂ)) (hy : ∀ i, Y i ∈ polys (slice K e))
    (h : ∀ a b, Record K e Y (fun i ↦ M i a b))
    (hd : ∀ i, v ((Jet.augmentation k).mapMatrix (M i)).det = 1)
    (a b : ι) :
    Record K e Y (fun i ↦ Ring.inverse (M i) a b) := by
  let m : Matrix ι ι (cuts K e Y k) := Matrix.of fun a b ↦ ⟨_, h a b⟩
  let f (i : I) := (Pi.evalRingHom _ i).comp (cuts K e Y k).subtype
  have hm : IsUnit m := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply cuts_unit hy
    intro i
    change v (Jet.augmentation k (f i m.det)) = 1
    rw [RingHom.map_det, RingHom.map_det]
    exact hd i
  have heq (i) : Ring.inverse (M i) a b = (Ring.inverse m a b).val i := by
    change Ring.inverse ((f i).mapMatrix m) a b = _
    rw [← map_inverse _ hm]
    rfl
  simp only [heq]
  exact (Ring.inverse m a b).property

end OAI.NumberTheory.ShaFiniteness.Jets.Record
