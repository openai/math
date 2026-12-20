module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Basic

/-! # Localization -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

variable {s t : Set F}

/-- Multiplicative set of nonzero denominators. -/
structure Denom (R : Span F) (s : Set F) : Prop where
  box : Box R
  le : ∀ ⦃x⦄, x ∈ s → x ∈ R
  one : 1 ∈ s
  mul : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x*y ∈ s
  ne : ∀ ⦃x⦄, x ∈ s → x ≠ 0

lemma mem_den (hx : x ∈ s) (h : x*y ∈ M) : y ∈ den M s :=
  mem_hull (s := {z | ∃ x ∈ s, x*z ∈ M}) ⟨x, hx, h⟩

lemma den_le : den M s ≤ N ↔ ∀ ⦃x y⦄, x ∈ s → x*y ∈ M → y ∈ N :=
  ⟨fun h _ _ a b => h (mem_den a b),
   fun h => hull_le.mpr fun _ ⟨_,a,b⟩ => h a b⟩

lemma den_mono (h : M ≤ N) (g : s ⊆ t) : den M s ≤ den N t :=
  den_le.mpr fun _ _ a b => mem_den (g a) (h b)

namespace Denom
variable (d : Denom R s)
include d

lemma pow (hx : x ∈ s) (n : ℕ) : x ^ n ∈ s := by
  induction n with
  | zero => simpa using d.one
  | succ n ih => rw [pow_succ]; exact d.mul ih hx

lemma le_den : M ≤ den M s := fun _ h => mem_den d.one (by silk)

lemma den_mem_iff (m : Over R M) :
    x ∈ den M s ↔ ∃ a ∈ s, a*x ∈ M := by
  refine ⟨fun h => ?_, fun ⟨_,ha,g⟩ => mem_den ha g⟩
  unfold den at h
  refine hull_induction (p := fun x => ∃ a ∈ s, a*x ∈ M)
    ⟨1, d.one, by silk⟩ ?_ (fun _ => id) h
  rintro y z ⟨a,ha,_⟩ ⟨b,hb,_⟩
  exact ⟨a*b, d.mul ha hb, by silk [d.le ha, d.le hb]⟩

lemma mem : x ∈ den R s ↔ ∃ a ∈ s, a*x ∈ R :=
  d.den_mem_iff d.box.over

lemma box_den : Box (den R s) := by
  refine ⟨d.box.one.trans d.le_den, Span.mul_le.mpr fun x y hx hy => ?_⟩
  obtain ⟨a,ha,_⟩ := d.mem.mp hx
  obtain ⟨b,hb,_⟩ := d.mem.mp hy
  exact mem_den (d.mul ha hb) (by rw [mul_mul_mul_comm]; silk [d.box])

lemma unit (hx : x ∈ s) : UnitAt (den R s) x :=
  ⟨d.ne hx, d.le_den (d.le hx), mem_den hx (by silk [d.box])⟩

lemma den_eq_mul (m : Over R M) : den M s = den R s * M := by
  refine le_antisymm (den_le.mpr fun a x ha h => ?_) (Span.mul_le.mpr fun a x ha h => ?_)
  · silk [d.unit ha]
  · obtain ⟨_,hb,_⟩ := d.mem.mp ha
    exact mem_den hb (by silk)

lemma over (m : Over R M) : Over (den R s) (den M s) := by
  silk [d.box_den, d.den_eq_mul m]

lemma pocket (p : Pocket R M) : Pocket (den R s) (den M s) :=
  ⟨d.over p.over, den_mono p.le le_rfl⟩

lemma den_inf (m : Over R M) (n : Over R N) :
    den (M ⊓ N) s = den M s ⊓ den N s := by
  refine le_antisymm (le_inf (den_mono inf_le_left le_rfl)
    (den_mono inf_le_right le_rfl)) (fun x hx => ?_)
  obtain ⟨a,ha,_⟩ := (d.den_mem_iff m).mp (by silk : x ∈ den M s)
  obtain ⟨b,hb,_⟩ := (d.den_mem_iff n).mp (by silk : x ∈ den N s)
  exact mem_den (d.mul ha hb) (by silk [d.le ha, d.le hb])

lemma contract (m : Over R M) (n : Over (den R s) N) (h : N ≤ den M s) :
    den (M ⊓ N) s = N := by
  silk [d.den_inf m (by silk [d.le_den (M := R)] : Over R N),
    d.den_eq_mul (by silk [d.le_den (M := R)] : Over R N), d.box_den]

lemma den_le_box (b : Box S) : den R s ≤ S ↔ R ≤ S ∧ ∀ x ∈ s, x⁻¹ ∈ S :=
  ⟨fun h => ⟨d.le_den.trans h, fun _ hx => h (d.unit hx).inv_mem⟩,
   fun ⟨_, g⟩ => den_le.mpr fun x y hx _ => by silk [g x hx, d.ne hx]⟩

lemma den_le_safe (b : Safe S) (h : R ≤ S) : den R s ≤ S :=
  (d.den_le_box b.box).mpr ⟨h, fun _ hx => b.inv (h (d.le hx))⟩

lemma prime (p : PrimeAt R P) (h : ∀ x ∈ s, x ∉ P) :
    PrimeAt (den R s) (den P s) ∧ R ⊓ den P s = P := by
  have e : R ⊓ den P s = P := by
    refine le_antisymm (fun x hx => ?_) (le_inf p.pocket.le d.le_den)
    obtain ⟨a,ha,_⟩ := (d.den_mem_iff p.pocket.over).mp (Span.mem_inf.mp hx).2
    silk [d.le ha, h a ha]
  have pk := d.pocket p.pocket
  have le : R ≤ den R s := d.le_den
  refine ⟨⟨d.box_den, pk, by silk, fun x y hx hy hxy => ?_⟩, e⟩
  obtain ⟨a,ha,_⟩ := d.mem.mp hx
  obtain ⟨b,hb,_⟩ := d.mem.mp hy
  have : (a*x)*(b*y) ∈ den P s := by
    rw [mul_mul_mul_comm]
    silk [d.le (d.mul ha hb)]
  silk [d.unit ha, d.unit hb]

end Denom

/-- The multiplicative set for localization. -/
def surround (R P : Span F) : Set F := {x | x ∈ R ∧ x ∉ P}

lemma loc_eq_den (R P : Span F) : loc R P = den R (surround R P) := rfl

lemma PrimeAt.surround (p : PrimeAt R P) : Denom R (surround R P) :=
  ⟨p.box, fun _ h => h.1, ⟨p.box.one_mem, by silk⟩,
    fun _ _ ⟨_,_⟩ ⟨_,_⟩ => ⟨by silk, by silk⟩, fun _ ⟨_,_⟩ => by silk⟩

namespace PrimeAt
variable (p : PrimeAt R P)
include p

lemma box_loc : Box (loc R P) := p.surround.box_den
lemma le_loc : R ≤ loc R P := p.surround.le_den

lemma loc_unit (hx : x ∈ R) (h : x ∉ P) : UnitAt (loc R P) x := p.surround.unit ⟨hx,h⟩

lemma mem_loc : x ∈ loc R P ↔ ∃ a ∈ R, a ∉ P ∧ a*x ∈ R :=
  p.surround.mem.trans (exists_congr fun _ => and_assoc)

lemma loc_mul_eq_den (m : Over R M) : loc R P * M = den M (Silk.surround R P) :=
  (p.surround.den_eq_mul m).symm

lemma mem_loc_mul (m : Over R M) : x ∈ loc R P * M ↔ ∃ a ∈ R, a ∉ P ∧ a*x ∈ M := by
  rw [p.loc_mul_eq_den m, p.surround.den_mem_iff m]
  exact exists_congr fun _ => and_assoc

lemma loc_contract : R ⊓ (loc R P * P) = P := by
  rw [p.loc_mul_eq_den p.pocket.over]
  exact (p.surround.prime p (fun _ h => h.2)).2

lemma local_loc : Local (loc R P) (loc R P * P) := by
  have b := p.box_loc
  have le := p.le_loc
  have e := p.loc_contract
  refine ⟨b, by silk, by silk, fun x hx g => ?_⟩
  obtain ⟨a,ha,ga,h⟩ := p.mem_loc.mp hx
  have u := p.loc_unit ha ga
  silk [p.loc_unit h (by silk)]

lemma loc_le (b : Box S) :
    loc R P ≤ S ↔ R ≤ S ∧ ∀ x ∈ R, x ∉ P → x⁻¹ ∈ S :=
  (p.surround.den_le_box b).trans (and_congr_right fun _ =>
    forall_congr' fun _ => and_imp)

lemma loc_le_local (l : Local S m) : loc R P ≤ S ↔ R ≤ S ∧ R ⊓ m ≤ P := by
  constructor
  · intro g
    refine ⟨p.le_loc.trans g, fun x hx => ?_⟩
    by_contra ne
    silk [p.loc_unit (Span.mem_inf.mp hx).1 ne]
  · rintro ⟨h,_⟩
    exact (p.loc_le l.box).mpr ⟨h, fun _ _ _ => by silk⟩

end PrimeAt

lemma Local.loc_eq (l : Local R m) : loc R m = R :=
  ((l.prime.loc_le_local l).mpr ⟨le_rfl, inf_le_right⟩).antisymm l.prime.le_loc

lemma MaxAt.loc_lift (h : MaxAt R m) (hx : x ∈ loc R m) :
    ∃ y ∈ R, x-y ∈ loc R m * m := by
  obtain ⟨a,ha,ga,w⟩ := h.prime.mem_loc.mp hx
  obtain ⟨b,hb,e⟩ := h.field ha ga
  refine ⟨x*(a*b), by silk, ?_⟩
  rw [← mul_one_sub]
  silk

lemma Box.mem_of_local (r : Box R) (m : Over R M)
    (h : ∀ Q, MaxAt R Q → x ∈ loc R Q * M) : x ∈ M := by
  by_contra g
  have pk : Pocket R (R ⊓ (M / ⌜x⌝)) := by silk
  obtain ⟨Q,q,le⟩ := r.maxAt pk (by silk)
  obtain ⟨a,ha,ga,w⟩ := (q.prime.mem_loc_mul m).mp (h Q q)
  silk

lemma Box.mem_of_loc (r : Box R) (h : ∀ Q, MaxAt R Q → x ∈ loc R Q) : x ∈ R :=
  r.mem_of_local r.over fun Q q => by silk [h Q q]

lemma Box.le_frac (r : Box R) : R ≤ frac R := r.zero_prime.le_loc

lemma Box.safe_frac (r : Box R) : Safe (frac R) := by
  unfold frac
  have l := r.zero_prime.local_loc
  exact ⟨l.box, fun _ => by silk⟩

lemma Box.mem_frac (r : Box R) : x ∈ frac R ↔ ∃ a ∈ R, a ≠ 0 ∧ a*x ∈ R := by
  simp only [frac, r.zero_prime.mem_loc, Span.mem_zero]

lemma Box.frac_le (r : Box R) (b : Safe K) : frac R ≤ K ↔ R ≤ K :=
  ⟨fun h => r.le_frac.trans h, fun h => r.zero_prime.surround.den_le_safe b h⟩

lemma Safe.frac_eq (b : Safe K) : frac K = K :=
  le_antisymm ((b.box.frac_le b).mpr le_rfl) b.box.le_frac

lemma Box.frac_mono (r : Box R) (b : Box S) (h : R ≤ S) : frac R ≤ frac S :=
  (r.frac_le b.safe_frac).mpr (h.trans b.le_frac)

lemma Box.frac_eq (r : Box R) (b : Box S) (h : R ≤ S) (g : S ≤ frac R) : frac S = frac R :=
  le_antisymm ((b.frac_le r.safe_frac).mpr g) (r.frac_mono b h)

lemma Denom.frac_den (d : Denom R s) : frac (den R s) = frac R :=
  d.box.frac_eq d.box_den d.le_den (d.den_le_safe d.box.safe_frac d.box.le_frac)

lemma PrimeAt.frac_loc (p : PrimeAt R P) : frac (loc R P) = frac R :=
  p.surround.frac_den

end OAI.NumberTheory.RankCircuits.XL.Silk
