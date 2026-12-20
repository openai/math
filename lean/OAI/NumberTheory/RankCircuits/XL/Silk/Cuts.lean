module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Den
public import OAI.NumberTheory.RankCircuits.XL.Silk.Mic
public import OAI.NumberTheory.RankCircuits.Mist.Absolute

/-! # Families of cuts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

variable {V W : Set (AbsoluteValue F ℝ)} {v w : AbsoluteValue F ℝ} {s : Set F}

/-- Cuts meeting the localization at `s`. -/
def incident (V : Set (AbsoluteValue F ℝ)) (s : Set F) : Set (AbsoluteValue F ℝ) :=
  {v | v ∈ V ∧ ∀ a ∈ s, v a = 1}

lemma mem_incident : v ∈ incident V s ↔ v ∈ V ∧ ∀ a ∈ s, v a = 1 := Iff.rfl

lemma cutBall_le (e : cutBall K v = cutBall K w) (hx : x ∈ K) :
    v x ≤ 1 ↔ w x ≤ 1 := by
  have : x ∈ cutBall K v ↔ x ∈ cutBall K w := by rw [e]
  exact ⟨fun h => (this.mp ⟨hx,h⟩).2, fun h => (this.mpr ⟨hx,h⟩).2⟩

namespace Cuts
variable (c : Cuts V K R)
include c

lemma le : R ≤ K := fun _ h => (c.mem.mp h).1
lemma bound (hv : v ∈ V) (hx : x ∈ R) : v x ≤ 1 := (c.mem.mp hx).2 v hv

lemma box : Box R :=
  ⟨Span.one_le.mpr (c.mem.mpr ⟨c.safe.box.one_mem, fun _ _ => by mist only⟩),
    Span.mul_le.mpr fun _ _ a b =>
      c.mem.mpr ⟨c.safe.box.mul_mem (c.le a) (c.le b),
        fun _ hv => by mist only [c.bound hv a, c.bound hv b]⟩⟩

lemma unit (hv : v ∈ V) (hx : UnitAt R x) : v x = 1 := by
  mist only [c.bound hv hx.mem, c.bound hv hx.inv_mem, hx.ne]

lemma unit_iff : UnitAt R x ↔ x ≠ 0 ∧ x ∈ K ∧ ∀ v ∈ V, v x = 1 :=
  ⟨fun h => ⟨h.ne, c.le h.mem, fun _ hv => c.unit hv h⟩,
    fun ⟨n,m,u⟩ =>
      ⟨n, c.mem.mpr ⟨m,fun _ hv => (u _ hv).le⟩,
        c.mem.mpr ⟨c.safe.inv m, fun _ hv => by mist only [u _ hv]⟩⟩⟩

lemma cancel_pow {n : ℕ} (hn : 0 < n) (hx : x ∈ K) (p : x ^ n ∈ R) : x ∈ R := by
  refine c.mem.mpr ⟨hx, fun v hv => ?_⟩
  mist only [c.bound hv p, hn]

lemma fraction (hx : x ∈ K) : ∃ a ∈ R, a ≠ 0 ∧ a*x ∈ R :=
  c.box.mem_frac.mp (c.field.symm ▸ hx)

end Cuts

def poles (V : Set (AbsoluteValue F ℝ)) (x : F) : Set (AbsoluteValue F ℝ) :=
  {v | v ∈ V ∧ 1 < v x}

lemma mem_poles : v ∈ poles V x ↔ v ∈ V ∧ 1 < v x := Iff.rfl

namespace Cuts
variable (c : Cuts V K R)
include c

lemma poles_finite (hx : x ∈ K) : (cutBall K '' poles V x).Finite := c.finite x hx

lemma poles_empty : x ∈ R ↔ x ∈ K ∧ poles V x = ∅ := by
  simp [c.mem, Set.eq_empty_iff_forall_notMem, mem_poles]

lemma pole (hx : x ∈ K) (g : x ∉ R) : (poles V x).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun e => g (c.poles_empty.mpr ⟨hx,e⟩)

lemma poles_mul_subset (hx : x ∈ R) : poles V (x*y) ⊆ poles V y :=
  fun _ ⟨hv,p⟩ => ⟨hv, by mist only [c.bound hv hx, p]⟩

/-- Minimize pole sets; valuations are not assumed pairwise inequivalent. -/
lemma minimize {ι : Type*} (f : ι → F) {s : Set ι} (hs : s.Nonempty)
    (h : ∀ i ∈ s, f i ∈ K) :
    ∃ i ∈ s, ∀ j ∈ s, poles V (f j) ⊆ poles V (f i) → poles V (f i) ⊆ poles V (f j) := by
  let m := measure fun i => (cutBall K '' poles V (f i)).ncard
  obtain ⟨i, hi, min⟩ := m.wf.has_min s hs
  refine ⟨i, hi, fun j hj sub => ?_⟩
  have b : cutBall K '' poles V (f i) ⊆ cutBall K '' poles V (f j) := by
    by_contra n
    exact min j hj (Set.ncard_lt_ncard ⟨Set.image_mono sub, n⟩ (c.poles_finite (h i hi)))
  rintro v hv
  obtain ⟨w,hw,e⟩ := b ⟨v,hv,rfl⟩
  exact ⟨hv.1, lt_of_not_ge fun g => hw.2.not_ge ((cutBall_le e (h j hj)).mpr g)⟩

lemma clear (d : Denom R s) (hx : x ∈ K) :
    ∃ a ∈ s, ∀ v ∈ V, v ∉ incident V s → v (a*x) ≤ 1 := by
  have ne : s.Nonempty := ⟨1,d.one⟩
  obtain ⟨a,ha,h⟩ := c.minimize (fun a => a*x) ne
    (fun _ g => c.safe.box.mul_mem (c.le (d.le g)) hx)
  refine ⟨a,ha,fun v hv g => ?_⟩
  by_contra! n
  refine g ⟨hv, fun b hb => (c.bound hv (d.le hb)).eq_or_lt.resolve_right fun lt => ?_⟩
  have pos : 0 < (v (a*x))⁻¹ := by mist only [n]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one pos lt
  specialize h (b^k * a) (d.mul (d.pow hb k) ha)
  rw [mul_assoc] at h
  have leak := (h (c.poles_mul_subset (d.le (d.pow hb k)))
    (mem_poles.mpr ⟨hv,n⟩)).2
  mist only [leak, hk]

lemma den (d : Denom R s) : Cuts (incident V s) K (den R s) where
  safe := c.safe
  field := d.frac_den.trans c.field
  ultra _ hv := c.ultra _ hv.1
  finite _ hx := (c.finite _ hx).subset (Set.image_mono fun _ h => ⟨h.1.1,h.2⟩)
  mem {x} := by
    constructor
    · intro h
      refine ⟨d.den_le_safe c.safe c.le h, fun v hv => ?_⟩
      obtain ⟨a,ha,w⟩ := d.mem.mp h
      mist only [c.bound hv.1 w, hv.2 a ha]
    · rintro ⟨hx,b⟩
      obtain ⟨a,ha,h⟩ := c.clear d hx
      refine mem_den ha (c.mem.mpr
        ⟨c.safe.box.mul_mem (c.le (d.le ha)) hx, fun v hv => ?_⟩)
      by_cases g : v ∈ incident V s
      · mist only [c.bound hv (d.le ha), b v g]
      · exact h v hv g

lemma loc (p : PrimeAt R P) : Cuts (incident V (surround R P)) K (loc R P) :=
  c.den p.surround

end Cuts

section Disk

/-- Valuation ring (when nonarchimedean). -/
def disk (v : AbsoluteValue F ℝ) : Span F := hull {x | v x ≤ 1}
/-- Its maximal ideal. -/
def core (v : AbsoluteValue F ℝ) : Span F := hull {x | v x < 1}

variable (na : IsNonarchimedean v)
include na

lemma mem_disk : x ∈ disk v ↔ v x ≤ 1 := by
  have : Mist.Ultra v := ⟨na⟩
  unfold disk
  refine ⟨hull_induction (p := fun x => v x ≤ 1) (by mist only) ?_ (fun _ => id),
    fun h => mem_hull h⟩
  intro _ _ a b
  mist only [a,b]

lemma mem_core : x ∈ core v ↔ v x < 1 := by
  have : Mist.Ultra v := ⟨na⟩
  unfold core
  refine ⟨hull_induction (p := fun x => v x < 1) (by mist only) ?_ (fun _ => id),
    fun h => mem_hull h⟩
  intro _ _ a b
  mist only [a,b]

lemma unit_disk : UnitAt (disk v) x ↔ v x = 1 :=
  ⟨fun h => by mist only [h.ne, (mem_disk na).mp h.mem, (mem_disk na).mp h.inv_mem],
    fun e => ⟨by mist only [e], (mem_disk na).mpr e.le,
      (mem_disk na).mpr (by mist only [e])⟩⟩

lemma local_disk : Local (disk v) (core v) where
  box := ⟨Span.one_le.mpr ((mem_disk na).mpr (by mist only)),
    Span.mul_le.mpr (by simp only [mem_disk na]; intro _ _; mist only)⟩
  pocket := ⟨Span.mul_le.mpr (by simp only [mem_disk na, mem_core na]; intro _ _; mist only),
    fun _ h => (mem_disk na).mpr ((mem_core na).mp h).le⟩
  proper := by rw [Span.one_le, mem_core na]; mist only
  inv := by simp only [mem_disk na, mem_core na]; intro _; mist only

lemma Safe.local_disk (h : Safe K) : Local (K ⊓ disk v) (K ⊓ core v) := by
  have := Silk.local_disk na
  exact ⟨by silk, by silk, by silk, fun _ => by silk⟩

lemma Safe.frac_disk (h : Safe K) : frac (K ⊓ disk v) = K := by
  have b := (h.local_disk na).box
  refine le_antisymm ((b.frac_le h).mpr inf_le_left) (fun x hx => ?_)
  have : x ∈ disk v ∨ x⁻¹ ∈ disk v := by simp only [mem_disk na]; mist only
  silk [b.safe_frac, b.le_frac, inv_inv x]

end Disk

namespace Cuts
variable (c : Cuts V K R)
include c

lemma mem_disk (hv : v ∈ V) : x ∈ disk v ↔ v x ≤ 1 := Silk.mem_disk (c.ultra _ hv)
lemma mem_core (hv : v ∈ V) : x ∈ core v ↔ v x < 1 := Silk.mem_core (c.ultra _ hv)

lemma le_disk (hv : v ∈ V) : R ≤ disk v := fun _ hx => (c.mem_disk hv).mpr (c.bound hv hx)
lemma center (hv : v ∈ V) : PrimeAt R (R ⊓ core v) :=
  (local_disk (c.ultra _ hv)).prime.contract c.box (c.le_disk hv)

lemma incident_iff : v ∈ incident V (surround R P) ↔ v ∈ V ∧ R ⊓ core v ≤ P := by
  rw [mem_incident]
  refine and_congr_right fun hv => ⟨?_,?_⟩
  · intro h x hx
    obtain ⟨h1,h2⟩ := Span.mem_inf.mp hx
    by_contra n
    exact ((c.mem_core hv).mp h2).ne (h x ⟨h1,n⟩)
  · rintro h x ⟨hx,n⟩
    refine (c.bound hv hx).eq_or_lt.resolve_right fun lt => ?_
    silk [(c.mem_core hv).mpr lt]

end Cuts

end OAI.NumberTheory.RankCircuits.XL.Silk
