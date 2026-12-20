module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Cuts
public import OAI.NumberTheory.RankCircuits.XL.Silk.Noeth

/-! # The winding module -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {K R I J M N m : Span F} {x y z f g : F} {n : ℕ}
variable {V : Set (AbsoluteValue F ℝ)} {v : AbsoluteValue F ℝ}

/-- Fractions winding a Kummer representative into an integral one. -/
def vest (K R : Span F) (n : ℕ) (f : F) : Span F :=
  hull {x | x ∈ K ∧ f * x ^ n ∈ R}

namespace Cuts
variable (c : Cuts V K R)
include c

lemma mem_vest (hn : 0 < n) (hf : f ∈ K) :
    x ∈ vest K R n f ↔ x ∈ K ∧ f * x ^ n ∈ R := by
  unfold vest
  refine ⟨hull_induction (p := fun x => x ∈ K ∧ f * x ^ n ∈ R)
    (by silk) ?_ (fun _ => id), fun h => mem_hull h⟩
  rintro y z ⟨hy,gy⟩ ⟨hz,gz⟩
  refine ⟨by silk, c.mem.mpr ⟨by silk [c.safe], fun v hv => ?_⟩⟩
  have : Mist.Ultra v := ⟨c.ultra _ hv⟩
  by_cases h : v (y-z) ≤ v y
  · mist only [pow_le_pow_left₀ (v.nonneg _) h n, c.bound hv gy]
  have w : v (y-z) ≤ v z := by mist only [h]
  mist only [pow_le_pow_left₀ (v.nonneg _) w n, c.bound hv gz]

lemma vest_le (hn : 0 < n) (hf : f ∈ K) : vest K R n f ≤ K :=
  fun _ h => ((c.mem_vest hn hf).mp h).1

lemma over_vest (hn : 0 < n) (hf : f ∈ K) : Over R (vest K R n f) := by
  refine Span.mul_le.mpr ?_
  simp only [c.mem_vest hn hf]
  intro x y
  rw [mul_pow]
  silk [c.le, c.safe, c.box]

lemma le_vest (hn : 0 < n) (hf : f ∈ R) : R ≤ vest K R n f :=
  fun _ _ => (c.mem_vest hn (c.le hf)).mpr (by silk [c.le, c.box])

lemma f_vest_le (hn : 0 < n) (hf : f ∈ R) : ⌜f⌝ * vest K R n f ≤ R := by
  rintro a h
  obtain ⟨x,hx,rfl⟩ := mem_atom_mul.mp h
  obtain ⟨_,_⟩ := (c.mem_vest hn (c.le hf)).mp hx
  refine c.cancel_pow hn (by silk [c.le,c.safe]) ?_
  rw [mul_pow]
  silk [c.box]

lemma twist_integral (hn : 0 < n) (hf : f ∈ K) :
    ∃ x ∈ K, x ≠ 0 ∧ f * x ^ n ∈ R := by
  obtain ⟨a,_,na,_⟩ := c.fraction hf
  exact ⟨a, c.le (by silk), na, by silk [c.box]⟩

lemma mixed (hn : 0 < n) (hf : f ∈ K)
    (hx : x ∈ vest K R n f) (hy : y ∈ vest K R n f)
    {i j : ℕ} (e : i+j = n) : f * x ^ i * y ^ j ∈ R := by
  rw [c.mem_vest hn hf] at hx hy
  refine c.cancel_pow hn (by silk [c.safe]) ?_
  rw [mul_pow,mul_pow, pow_right_comm x i n, pow_right_comm y j n]
  rw [show f ^ n = f ^ i * f ^ j by rw [← pow_add,e]]
  silk +rotate [c.box, mul_pow f (x ^ n) i, mul_pow f (y ^ n) j]

lemma vest_pair (hn : 0 < n) (hf : f ∈ R) (hx : x ∈ vest K R n f) :
    ∃ a ∈ R, a * x = f * x ^ n := by
  have one := c.le_vest hn hf c.box.one_mem
  have e : n-1+1=n := Nat.sub_add_cancel hn
  have h := c.mixed hn (c.le hf) hx one e
  rw [one_pow,mul_one] at h
  exact ⟨_,h,by rw [mul_assoc, ← pow_succ,e]⟩

end Cuts

namespace CutRoot

lemma one (k : Safe K) : CutRoot V K n 1 :=
  ⟨one_ne_zero,k.box.one_mem,fun v _ => ⟨1,k.box.one_mem,by simp⟩⟩

lemma mul (k : Safe K) (a : CutRoot V K n f) (b : CutRoot V K n g) :
    CutRoot V K n (f*g) := by
  refine ⟨mul_ne_zero a.ne b.ne,k.box.mul_mem a.mem b.mem,fun v hv => ?_⟩
  obtain ⟨x,hx,vx⟩ := a.root v hv
  obtain ⟨y,hy,vy⟩ := b.root v hv
  exact ⟨x*y,by silk,by rw [mul_pow,mul_mul_mul_comm,map_mul,vx,vy,one_mul]⟩

lemma inv (k : Safe K) (a : CutRoot V K n f) : CutRoot V K n f⁻¹ := by
  refine ⟨inv_ne_zero a.ne,k.inv a.mem,fun v hv => ?_⟩
  obtain ⟨x,hx,vx⟩ := a.root v hv
  exact ⟨x⁻¹,by silk,by rw [inv_pow, ← mul_inv, map_inv₀, vx, inv_one]⟩

lemma pow (k : Safe K) (nx : x ≠ 0) (hx : x ∈ K) : CutRoot V K n (x ^ n) :=
  ⟨pow_ne_zero _ nx,by silk,fun v _ => ⟨x⁻¹,by silk,by
    rw [← mul_pow,mul_inv_cancel₀ nx,one_pow,map_one]⟩⟩

lemma twist (k : Safe K) (a : CutRoot V K n f) (nx : x ≠ 0) (hx : x ∈ K) :
    CutRoot V K n (f * x ^ n) := a.mul k (.pow k nx hx)

lemma prod (k : Safe K) {ι : Type*} {s : Finset ι} {f : ι → F}
    (h : ∀ i ∈ s, CutRoot V K n (f i)) : CutRoot V K n (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one k
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact mul k h.1 (ih h.2)

end CutRoot

lemma Cartier.untwist (k : Safe K) (hx : x ∈ K) (h : Cartier K R n (f * x ^ n)) :
    Cartier K R n f := by
  obtain ⟨y,hy,u⟩ := h
  exact ⟨x*y,by silk,by rwa [mul_pow, ← mul_assoc]⟩

namespace Sheet
variable (s : Sheet V K R m)
include s

lemma noeth_vest (hn : 0 < n) (a : CutRoot V K n f) (hf : f ∈ R) :
    Noeth R (vest K R n f) := by
  refine (s.noeth.mul_atom f⁻¹).sub (s.cuts.over_vest hn a.mem) ?_
  silk [s.cuts.f_vest_le hn hf, a.ne]

lemma saturate (hx : x ∈ K) (h : ⌜x⌝ * m ≤ R) : x ∈ R := by
  refine s.cuts.mem.mpr ⟨hx, fun v hv => ?_⟩
  obtain ⟨y,hy,vy⟩ := s.below v hv
  mist only [s.cuts.bound hv (show x*y ∈ R by silk), vy]

lemma saturate_vest (hn : 0 < n) (hf : f ∈ K) (hx : x ∈ K)
    (h : ⌜x⌝ * m ≤ vest K R n f) : x ∈ vest K R n f := by
  refine (s.cuts.mem_vest hn hf).mpr ⟨hx,s.cuts.mem.mpr ⟨by silk [s.cuts.safe], ?_⟩⟩
  intro v hv
  obtain ⟨y,hy,vy⟩ := s.below v hv
  have w := ((s.cuts.mem_vest hn hf).mp (show x*y ∈ vest K R n f by silk)).2
  rw [mul_pow] at w
  have := s.cuts.bound hv w
  rwa [← mul_assoc, map_mul, map_pow, vy, one_pow, mul_one] at this

lemma dimension (ne : m ≠ 0) (hx : x ∈ m) :
    ∃ y ∈ m, ∀ n : ℕ, y ^ n ∉ R * ⌜x⌝ := by
  by_contra! q
  obtain ⟨z,hz,nz⟩ := SetLike.not_le_iff_exists.mp (show ¬m ≤ 0 by silk)
  obtain ⟨_,w⟩ := q z hz
  have u : UnitAt R x := by
    refine s.cuts.unit_iff.mpr ⟨by silk,by silk [s.point,s.cuts.le],fun v hv => ?_⟩
    obtain ⟨y,hy,vy⟩ := s.below v hv
    obtain ⟨n,t⟩ := q y hy
    obtain ⟨a,ha,e⟩ := mem_mul_atom.mp t
    have g : v (a*x) = 1 := by rw [e,map_pow,vy,one_pow]
    mist only [g, s.cuts.bound hv ha, s.cuts.bound hv (s.point.pocket.le hx)]
  silk [s.point]

end Sheet

end OAI.NumberTheory.RankCircuits.XL.Silk
