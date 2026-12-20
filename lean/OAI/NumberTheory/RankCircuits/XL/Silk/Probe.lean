module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Vest

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {K R I J M N m : Span F} {x y z f g : F} {n : ℕ}
variable {V : Set (AbsoluteValue F ℝ)} {v : AbsoluteValue F ℝ}

lemma Noeth.vmax (r : Box R) (h : Noeth R M)
    (na : IsNonarchimedean v) (le : R ≤ disk v)
    {s : Set F} (ne : s.Nonempty) (sub : ∀ x ∈ s, x ∈ M) :
    ∃ x ∈ s, ∀ y ∈ s, v y ≤ v x := by
  have : Nonempty s := ne.to_subtype
  have : Mist.Ultra v := ⟨na⟩
  let A (x : s) := Span.ofPred (fun y => y ∈ M ∧ v y ≤ v x)
    ⟨by silk, by mist only⟩ (by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨by silk, by mist only [a,b]⟩)
  have mem {x y} : y ∈ A x ↔ y ∈ M ∧ v y ≤ v (x : F) := Span.mem_ofPred
  have o (x) : Over R (A x) := Span.mul_le.mpr fun _ _ g w =>
    let ⟨_,b⟩ := mem.mp w
    mem.mpr ⟨by silk, by mist only [b,(mem_disk na).mp (le g)]⟩
  have mono (x y : s) (g : v x ≤ v y) : A x ≤ A y :=
    fun _ w => mem.mpr ⟨(mem.mp w).1,(mem.mp w).2.trans g⟩
  have d : Directed (· ≤ ·) A := by
    intro x y
    rcases le_total (v x) (v y) with g|g
    · exact ⟨y,mono x y g,le_rfl⟩
    · exact ⟨x,le_rfl,mono y x g⟩
  obtain ⟨x,g⟩ := h.directed r d o (fun _ _ w => (mem.mp w).1)
  refine ⟨x,x.prop,fun y hy => ?_⟩
  exact (mem.mp (g ⟨y,hy⟩ (mem.mpr ⟨sub y hy,le_rfl⟩))).2

namespace Cuts
variable (c : Cuts V K R)
include c

/-- Find a fraction z with smaller, "irreducible" pole set.
On all fractions regular away from this set, regularity is then
decided by a single value. -/
lemma isolated (hx : x ∈ K) (g : x ∉ R) :
    ∃ z ∈ K, poles V z ⊆ poles V x ∧
      ∃ v ∈ V, 1 < v z ∧ ∀ y ∈ K, poles V y ⊆ poles V z → v y ≤ 1 → y ∈ R := by
  let s := {z | z ∈ K ∧ z ∉ R ∧ poles V z ⊆ poles V x}
  have ne : s.Nonempty := ⟨x,hx,g,le_rfl⟩
  obtain ⟨z,⟨hz,nz,sub⟩,min⟩ := c.minimize id ne (fun _ h => h.1)
  obtain ⟨v,h⟩ := c.pole hz nz
  refine ⟨z,hz,sub,v,h.1,h.2,fun y hy e b => ?_⟩
  by_contra n
  exact (min y ⟨hy,n,e.trans sub⟩ e h).2.not_ge b

/-- Clear away from a minimal pole set, with the multiplier of value 1 there. -/
lemma isolated_clear (h : Noeth R R) (hz : z ∈ K) (hv : v ∈ V) (big : 1 < v z)
    (restore : ∀ y ∈ K, poles V y ⊆ poles V z → v y ≤ 1 → y ∈ R)
    (hx : x ∈ K) :
    ∃ d ∈ R, poles V (d*x) ⊆ poles V z ∧ v d = 1 := by
  have flip {w : F} :
      poles V w ⊆ poles V z ↔ ∀ u ∈ V, u z ≤ 1 → u w ≤ 1 :=
    ⟨fun g u vu b => le_of_not_gt fun l => (g ⟨vu,l⟩).2.not_ge b,
      fun g _ ⟨vu,l⟩ => ⟨vu,lt_of_not_ge fun b => l.not_ge (g _ vu b)⟩⟩
  let s := {d | d ∈ R ∧ poles V (d*x) ⊆ poles V z}
  obtain ⟨b,hb,nb,e⟩ := c.fraction hx
  have bs : b ∈ s := ⟨hb,flip.mpr fun _ vu _ => c.bound vu e⟩
  obtain ⟨d,⟨hd,sub⟩,max⟩ := h.vmax c.box (c.ultra _ hv) (c.le_disk hv)
    (show s.Nonempty from ⟨b,bs⟩) (fun _ g => g.1)
  refine ⟨d,hd,sub,?_⟩
  have pd : 0 < v d := by mist only [max b bs, nb]
  have stubborn (k : ℕ) : 1 < v (z * d ^ k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      by_contra! w
      have y : z * d ^ k * d ∈ R := by
        refine restore _ (by silk [c.le,c.safe]) (flip.mpr fun u vu t => ?_) w
        mist only [t,c.bound vu hd, c.bound vu (c.box.pow_mem hd k)]
      have t : z * d ^ k * d ∈ s := by
        refine ⟨y,flip.mpr fun u vu t => ?_⟩
        rw [mul_assoc]
        mist only [t,c.bound vu (c.box.pow_mem hd k), flip.mp sub u vu t]
      mist only [max _ t, ih, pd]
  refine (c.bound hv hd).eq_or_lt.resolve_right fun lt => ?_
  obtain ⟨k,w⟩ := exists_pow_lt_of_lt_one (show 0 < (v z)⁻¹ by mist only [big]) lt
  mist only [stubborn k, w]

/-- Maximize cuts where an element has value 1, caring only about a
specified subset. Use noetherianity of the ring. -/
lemma maximize_units (h : Noeth R R) {ι : Type*} [Nonempty ι]
    (f : ι → F) (hf : ∀ i, f i ∈ R) {U} (sub : U ⊆ V) :
    ∃ i, ∀ j, (∀ v ∈ U, v (f i) = 1 → v (f j) = 1) →
      (∀ v ∈ U, v (f j) = 1 → v (f i) = 1) := by
  let p := fun M => Pocket R M ∧ ∃ i, ∀ v ∈ U, v (f i) ≠ 1 → M ≤ core v
  obtain ⟨a⟩ := ‹Nonempty ι›
  have init : p 0 := ⟨by silk,a,fun _ _ _ => bot_le⟩
  obtain ⟨M,⟨m,i,e⟩,max⟩ := (h.acc c.box).maximal (p := p)
    (fun _ g => ⟨g.1.over,g.1.le⟩) ⟨0,init⟩
  refine ⟨i,fun j g v vu w => ?_⟩
  have gain : p (M + R * ⌜f j⌝) := by
    refine ⟨by silk [c.box,hf j], j, fun u hu n => ?_⟩
    have : f j ∈ core u := (c.mem_core (sub hu)).mpr
      ((c.bound (sub hu) (hf j)).lt_of_ne n)
    silk [local_disk (c.ultra _ (sub hu)), c.le_disk (sub hu), e u hu (mt (g u hu) n)]

  by_contra n
  have : f j ∈ core v := by silk [e v vu n, max gain le_sup_left,c.box]
  exact ((c.mem_core (sub vu)).mp this).ne w

private lemma takes (hv : v ∈ V)
    (unit : v (f * x ^ n) = 1) (lt : v (f * y ^ n) < 1) :
    v (f * (x+y) ^ n) = 1 := by
  have : Mist.Ultra v := ⟨c.ultra _ hv⟩
  have w : v y < v x := by
    by_contra! g
    mist only [unit, lt, pow_le_pow_left₀ (v.nonneg x) g n]
  have e : v (x+y) = v x := by mist only [w]
  rwa [map_mul,map_pow,e, ← map_pow, ← map_mul]

/-- Uncovered zeros of f carry no poles singly supported there. -/
lemma sweep (h : Noeth R R) (hn : 0 < n)
    (r : CutRoot V K n f) (hf : f ∈ R) :
    ∃ y ∈ vest K R n f, ∀ a ∈ K,
      (∀ v ∈ poles V a, v f < 1 ∧ v (f * y ^ n) < 1) → a ∈ R := by
  let J := vest K R n f
  have mem (x : F) : x ∈ J ↔ x ∈ K ∧ f * x ^ n ∈ R := c.mem_vest hn r.mem
  let U := {v | v ∈ V ∧ v f < 1}
  obtain ⟨⟨y,hy⟩,max⟩ := c.maximize_units h
    (fun x : J => f * (x : F) ^ n)
    (fun x => ((mem _).mp x.prop).2) (show U ⊆ V from fun _ w => w.1)
  refine ⟨y,hy,fun a ha miss => ?_⟩
  by_contra g
  obtain ⟨z,hz,sub,v,hv,big,restore⟩ := c.isolated ha g
  obtain ⟨b,hb,w⟩ := r.root v hv
  obtain ⟨d,hd,s,vd⟩ := c.isolated_clear h hz hv big restore hb
  let x := d*b
  have xk : x ∈ K := by silk [c.safe,c.le]
  have ux : v (f * x ^ n) = 1 := by
    have e : v x = v b := by mist only [vd]
    rwa [map_mul,map_pow,e, ← map_pow, ← map_mul]
  have power (u : AbsoluteValue F ℝ) (b : u x ≤ 1) : u (x ^ n) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ (u.nonneg _) b
  have xj : x ∈ J := by
    refine (mem _).mpr ⟨xk,restore _ (by silk only [c.safe,r.mem,xk]) ?_ ux.le⟩
    rintro u ⟨hu,l⟩
    refine s ⟨hu, lt_of_not_ge fun b => ?_⟩
    mist only [l,c.bound hu hf,power u b]
  have gain u (hu : u ∈ U) (prev : u (f * y ^ n) = 1) :
      u (f * (y+x) ^ n) = 1 := by
    have b : u x ≤ 1 := le_of_not_gt fun l =>
      (miss u (sub (s ⟨hu.1,l⟩))).2.ne prev
    exact c.takes hu.1 prev (by mist only [hu.2,power u b])
  obtain ⟨hvf,lt⟩ := miss v (sub ⟨hv,big⟩)
  refine lt.ne (max ⟨y+x,add_mem hy xj⟩ gain v ⟨hv,hvf⟩ ?_)
  change v (f * (y+x) ^ n) = 1
  rw [add_comm]
  exact c.takes hv ux lt

/-- One test fraction controls cancellation of f. -/
lemma probe (h : Noeth R R) (hn : 0 < n)
    (r : CutRoot V K n f) (hf : f ∈ R) :
    ∃ y ∈ vest K R n f, ∀ a ∈ R, a * y ∈ R → a ^ n / f ∈ R := by
  obtain ⟨y,hy,detect⟩ := c.sweep h hn r hf
  refine ⟨y,hy,fun a ha g => detect _ (by silk [c.safe,c.le]) ?_⟩
  rintro v ⟨hv,p⟩
  have w := c.bound hv (c.box.pow_mem g n)
  rw [mul_pow] at w
  mist only [p,w,c.bound hv (c.box.pow_mem ha n)]

end Cuts

end OAI.NumberTheory.RankCircuits.XL.Silk
