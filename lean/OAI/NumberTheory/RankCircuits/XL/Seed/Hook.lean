module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Match

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S T : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)

local notation "k" => ZMod p

structure Hook (T : Finset Nat.Primes) (z : S → GQ → k) where
  χ : GQ → k
  start (q : S) (g) (t) (m : t ∈ d.b.den) : z q (t*g) = z q g - χ t
  finish (q : S) (g h) : z q (g * loc q.val h) = z q g
  quiet : ∀ᶠ t in 𝓝 1, χ t = 0
  usual : ∀ q ∉ S ∪ T, ∀ h ∈ inertia q, ∀ g, χ (g⁻¹ * loc q h * g) = 0

namespace Hook
variable {d} {z : S → GQ → ZMod p}
variable (b : d.Hook T z)

lemma one : b.χ 1 = 0 := b.quiet.self_of_nhds

lemma mul {t} (m : t ∈ d.b.den) {g} (n : g ∈ d.b.den) :
    b.χ (t*g) = b.χ t + b.χ g := by
  have e := b.start d.station 1 _ (d.b.den.mul_mem m n)
  rw [mul_assoc,b.start _ _ _ m,b.start _ _ _ n,sub_sub,add_comm (b.χ g)] at e
  exact sub_right_inj.mp e.symm

lemma inv {t} (m : t ∈ d.b.den) : b.χ t⁻¹ = -b.χ t := by
  rw [eq_neg_iff_add_eq_zero,← b.mul (d.b.den.inv_mem m) m,inv_mul_cancel,one]

def knot : Subgroup GQ where
  carrier := {t | t ∈ d.b.den ∧ b.χ t = 0}
  one_mem' := ⟨one_mem _,b.one⟩
  mul_mem' h n := ⟨mul_mem h.1 n.1,by rw [b.mul h.1 n.1,h.2,n.2,add_zero]⟩
  inv_mem' h := ⟨inv_mem h.1,by rw [b.inv h.1,h.2,neg_zero]⟩

lemma knot_open : IsOpen (b.knot : Set GQ) :=
  b.knot.isOpen_of_mem_nhds (inter_mem (d.b.den_open.mem_nhds d.b.den.one_mem) b.quiet)

variable {L : Type} [Field L] [NumberField L] {c : Emb L}

lemma sky (ec : c.den = b.knot) : ClearSky L (S ∪ T) := by
  intro q m
  rw [c.glass_iff,ec]
  exact fun h n g ↦ ⟨(d.b.glass_iff _).mp ((d.sky.mono Finset.subset_union_left) q m)
    _ n _, b.usual q m h n g⟩

lemma target (ec : c.den = b.knot) (v : V L) :
    ∃ x, ∀ (q : S) (g : GQ), post q.val (g⁻¹ • c) = v →
      c x = spark (z q g) := by
  by_cases hit : ∃ (q : S) (g : GQ), post q.val (g⁻¹ • c) = v
  swap; · exact ⟨0,fun q g e ↦ (hit ⟨_,_,e⟩).elim⟩
  obtain ⟨q,g,rfl⟩ := hit
  obtain ⟨x,h⟩ := (c.foreign (spark (z q g))).mp (by
    rw [ec]; exact fun t m ↦ d.fixed_spark m.1 _)
  refine ⟨x,fun r t e ↦ ?_⟩
  have : r = q := Subtype.ext (by simpa only [post_p] using congrArg V.p e)
  subst r
  obtain ⟨u,hu⟩ := ((post_spec q.val).fiber ..).mp e
  have m : g * loc q.val u * t⁻¹ ∈ b.knot := by
    rw [← ec]
    change _ • c = c
    rw [mul_smul,mul_smul,hu,smul_inv_smul]
  have w := b.start q t _ m.1
  rw [inv_mul_cancel_right,b.finish,m.2,sub_zero] at w
  rw [h,w]

lemma aim (ec : c.den = b.knot) (δ : Nat.Primes → ℝ)
    (pos : ∀ q, 0 < δ q) (lt : ∀ q, δ q < 1) :
    ∃ y, ∀ (q : S) g, Close q.val g (δ q.val) (c y) (spark (z q g)) := by
  choose x hx using b.target ec
  have (v : V L) : ∃ n : ℤ, v.digit ^ n ≤ δ v.p := by
    obtain ⟨n,h⟩ := (v.digit_tendsto.eventually (ge_mem_nhds (pos v.p))).exists
    exact ⟨_,h⟩
  choose n hn using this
  obtain ⟨y,h,-⟩ := approximate 0 (over L S) x n
  refine ⟨y,fun q g ↦ .make (lt _) (spark_norm ..) ?_⟩
  have e := h (post q.val (g⁻¹ • c)) (by simp)
  rw [post_halo] at e
  rw [← hx _ q g rfl,← map_sub]
  exact e.trans (by simpa only [post_p] using hn (post q.val (g⁻¹ • c)))

def image : AddSubgroup k where
  carrier := {x | ∃ t ∈ d.b.den, b.χ t = x}
  zero_mem' := ⟨1,one_mem _,b.one⟩
  add_mem' := by
    rintro _ _ ⟨g,m,rfl⟩ ⟨h,n,rfl⟩
    exact ⟨_,mul_mem m n,b.mul m n⟩
  neg_mem' := by
    rintro _ ⟨g,m,rfl⟩
    exact ⟨_,inv_mem m,b.inv m⟩

omit [NumberField L] in
lemma term (ec : c.den = b.knot) (y : L) (j : b.image) :
    ∃ w : QB, ∀ t ∈ d.b.den, b.χ t = j.val →
      w = t (c y) / spark j.val := by
  obtain ⟨g,m,h⟩ := j.prop
  refine ⟨g (c y) / spark j.val,fun t n e ↦ ?_⟩
  have u : g⁻¹ * t ∈ c.den := by
    rw [ec]
    exact ⟨mul_mem (inv_mem m) n,
      by rw [b.mul (inv_mem m) n,b.inv m,h,e,neg_add_cancel]⟩
  have v : t (c y) = g (c y) := g.symm.injective (by
    rw [AlgEquiv.symm_apply_apply]
    exact DFunLike.congr_fun u y)
  rw [v]

lemma root (ec : c.den = b.knot) {r : ℝ} (pos : 0 < r) (lt : r < 1) :
    ∃ y : QB, (∀ (q : S) g, Close q.val g r y (spark (z q g))) ∧
      ∀ t ∈ d.b.den, t y / spark (b.χ t) = y := by
  let n := Fintype.card b.image
  let δ (q) := r * ‖(n : QL q)‖
  have pn : 0 < n := Fintype.card_pos
  have pd (q) : 0 < δ q := mul_pos pos (norm_pos_iff.mpr (by exact_mod_cast pn.ne'))
  obtain ⟨x,hx⟩ := b.aim ec δ pd (fun q ↦ (mul_le_of_le_one_right pos.le
    (IsUltrametricDist.norm_natCast_le_one ..)).trans_lt lt)

  choose w hw using b.term ec x
  refine ⟨(∑ j, w j) / n,fun q g ↦ .make lt (spark_norm ..) ?_,fun t m ↦ ?_⟩
  · rw [div_sub' (show (n : QB) ≠ 0 by exact_mod_cast pn.ne'),map_div₀,norm_div,
      map_natCast,div_le_iff₀ (norm_pos_iff.mpr (by exact_mod_cast pn.ne'))]
    have sum : (∑ _ : b.image, spark (z q g)) = n * spark (z q g) := by simp [n]
    rw [← sum,← Finset.sum_sub_distrib,map_sum]
    refine Finset.sum_induction _ (fun y ↦ ‖y‖ ≤ δ q.val)
      (fun _ _ h e ↦ (IsUltrametricDist.norm_add_le_max ..).trans (max_le h e))
      (by rw [norm_zero]; exact (pd _).le) (fun j _ ↦ ?_)
    obtain ⟨t,m,e⟩ := j.prop
    have h := ((hx q (t⁻¹*g)).move t).div
      (.self (pd _).le (spark_norm _ _ j.val))
    rw [d.fixed_spark m,← spark_sub,← e,← b.start _ _ _ m,mul_inv_cancel_left,e] at h
    rw [hw j t m e]
    exact h.bound
  · rw [map_div₀,map_natCast,div_right_comm,map_sum,Finset.sum_div]
    congr 1
    let i : b.image := ⟨_,t,m,rfl⟩
    refine Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun j ↦ ?_)
    obtain ⟨g,h,e⟩ := j.prop
    change t (w j) / spark i.val = w (i+j)
    rw [hw j g h e, hw _ (t*g) (mul_mem m h) ((b.mul m h).trans (by rw [e]; rfl)),
      map_div₀,d.fixed_spark m,AddSubgroup.coe_add,spark_add,AlgEquiv.mul_apply]
    simp [div_eq_mul_inv,mul_assoc]

include b in
lemma realize {s : Salvo K S p} (u : Tuning s) :
    ∃ m : s.Circle T, d.Match u z m := by
  obtain ⟨L,f,n,c,ec⟩ := Emb.nest _ b.knot_open
  obtain ⟨y,h,e⟩ := b.root ec u.pos u.lt
  obtain ⟨w,pow⟩ := (d.b.foreign (y^(p:ℕ))).mp (by
    intro g m
    rw [map_pow,(div_eq_iff (spark_ne _)).mp (e g m),mul_pow,spark_pow,mul_one])
  have ne : w ≠ 0 := fun z ↦ pow_ne_zero (p:ℕ) (h d.station 1).ne (by rw [← pow,z,map_zero])
  let x := Token.of w ne
  have enter : x ∈ s.new.U := d.gate u x (by
    intro q g; rw [Token.of_raw,pow,← spark_pow (z q g)]; exact (h q g).pow _)

  obtain ⟨i,ei⟩ := Emb.pull (show c.den ≤ d.b.den by rw [ec]; exact fun _ m ↦ m.1)
  obtain ⟨v,rfl⟩ := (c.foreign y).mp (by
    rw [ec]
    intro t m
    have a := e t m.1; rwa [m.2,spark_zero,div_one] at a)
  have mul : i w = v^(p:ℕ) := c.injective (by rw [map_pow,← pow,← ei]; rfl)
  obtain ⟨m,sign⟩ := s.sign_make T x enter (by
    intro j t s
    obtain ⟨j,rfl⟩ := below_surj i j
    have g := b.sky ec _ (Finset.mem_union.not.mpr (not_or.mpr ⟨s,t⟩))
    rw [div_token,Token.of_raw,← g.div_below _ _ _ (below_p ..).symm,mul,divisor_pow]
    simp)
  exact ⟨m,c v,x,sign,pow.symm,h⟩
