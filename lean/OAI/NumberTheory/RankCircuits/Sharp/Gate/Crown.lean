module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Track
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Tie

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage Filter

variable {K : Type} [Field K] {R : Stage K}

namespace Stage

/-- Layer part of the test at 2. -/
structure Layers (R : Stage K) where
  port : ℕ → R.Port
  all n : (port n).All
  anti : Antitone port
  product a b : (port a).Product (port b) (port (a+b))
  twice n x : port n x → port (n+1) (x+x)
  strict n x : port n x → port (2*n+1) (x^2) → port (n+1) x

namespace Layers

/-- Level n on positive slices. -/
def Level (B : R.Layers) (n : ℕ) := (B.port n).On

namespace Level

variable {B : R.Layers} {m n : ℕ} {x y : R.A}

lemma lower (h : B.Level n x) (e : m ≤ n) : B.Level m x :=
  fun p => B.anti e (h p)

lemma add (h : B.Level n x) (g : B.Level n y) : B.Level n (x+y) := Port.On.add h g

lemma sub (h : B.Level n x) (g : B.Level n y) : B.Level n (x-y) := Port.On.sub h g

lemma sum {I : Type*} {x : I → R.A} {s : Finset I} (h : ∀ i ∈ s, B.Level n (x i)) :
    B.Level n (∑ i ∈ s, x i) :=
  Port.On.sum h

end Level
end Layers
end Stage

namespace Crown

/-- The properties of the pure crown (output at index 0). -/
structure Pure (L : ℕ) (p y : R.A) : Prop where
  quiet (h : R.Hue) : h.ink.On p → h.ink.On y
  level (B : R.Layers) (n : ℕ) : B.Level n p → B.Level (L*n) y
  next (B : R.Layers) (n : ℕ) : B.Level n p → B.Level (L*n+1) y → B.Level (n+1) p

variable {x p y : R.A} {L : ℕ} {d : Knife}

lemma Pure.refl (p : R.A) : Pure 1 p p :=
  ⟨fun _ => id,fun _ _ => by rw [one_mul]; exact id,
    fun _ _ _ => by rw [one_mul]; exact id⟩

lemma Pure.tie (g : Pure L p x) (hx : R.Pos x)
    (hd : d.t = 1/2) (h : d.Tied x x y) : Pure (2*L) p y where
  quiet c hp := h.ideal hd hx hx c.all c.ideal (g.quiet c hp)
  level B n hp := by
    rw [mul_assoc,two_mul]
    exact h.on hd hx hx (B.all _) (B.all _) (B.all _) (B.product _ _)
      (g.level B n hp) (g.level B n hp)
  next B n hp hy := by
    rw [mul_assoc] at hy
    exact g.next B n hp
      (Knife.diagonal hd (B.all (L*n)) (B.all (2*(L*n)))
        (by rw [two_mul]; exact B.product _ _)
        (B.twice _) (B.strict _) hx (g.level B n hp) h hy)

/-- Guarantees at a test, for a whole row of trees up to order L. -/
structure Row (L : ℕ) (η : ℝ) (x p : R.A) (out : ℕ → R.A) : Prop where
  pure : Pure L p (out 0)
  specialize (h : R.Hue) (a : K) (matchup : h.Like x (a • p)) (m : ℕ) (hm : m ≤ L) :
    h.Like (out m) (a^m • out 0)
  track (T : R.Track) (z ε : ℝ) :
    T.Window 1 z ε x → T.On 0 p → ∀ m, m ≤ L →
    T.Window m (z + log L) (ε-4*η*L) (out m)

lemma Row.single {η : ℝ} (hη : 0 ≤ η) {u : ℕ → R.A} (hp : u 0 = p) (hx : u 1 = x) :
    Row 1 η x p u := by
  subst p; subst x
  refine ⟨.refl _,?_,?_⟩
  · rintro c a cmp (_|_|m) hm
    · rw [pow_zero,one_smul]; exact .refl _
    · rw [pow_one]; exact cmp
    · omega
  · rintro T z ε hx hp (_|_|m) hm
    · exact hp.window
    · rw [Nat.cast_one,log_one,add_zero]
      exact hx.shrink (by cash)
    · omega

lemma log_near (hd : d.t = 1/2) (small : d.eta ≤ 1/8)
    {r a : ℝ} (hr : 0 < r) (h : d.Near r a) :
    |log a + log 2 - log r| ≤ 4*d.eta := by
  have ha := h.pos hr
  rcases h with ⟨l,u⟩
  unfold Knife.lo at l; unfold Knife.hi at u
  rw [hd] at l u
  have up : (a*2)/r ≤ 1+4*d.eta := by cash [d.pos]
  have low : r/(a*2) ≤ 1+4*d.eta := by
    have : r ≤ 4*a := by cash
    cash [d.pos]
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < a*2/r)
  have h2 := log_le_sub_one_of_pos (by positivity : 0 < r/(a*2))
  rw [log_div (by positivity) (by positivity),log_mul ha.ne' (by norm_num)] at h1 h2
  cash only [up,low,h1,h2]

lemma Row.double {u v : ℕ → R.A} (hu : Row L d.eta x p u) (hL : 1 ≤ L)
    (fwd : ∀ m, R.Pos (u m)) (hd : d.t = 1/2) (small : d.eta ≤ 1/8)
    (hv : ∀ m, m ≤ 2*L → ∃ i j, i ≤ L ∧ j ≤ L ∧ i+j=m ∧ d.Tied (u i) (u j) (v m)) :
    Row (2*L) d.eta x p v := by
  have tied0 : d.Tied (u 0) (u 0) (v 0) := by
    obtain ⟨i,j,_,_,e,g⟩ := hv 0 (Nat.zero_le _)
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp e
    exact g
  refine ⟨hu.pure.tie (fwd _) hd tied0,?_,?_⟩
  · intro h a cmp m hm
    obtain ⟨i,j,hi,hj,rfl,g⟩ := hv m hm
    rw [pow_add]
    exact g.congr (tied0.scale _ _) hd (fwd _) (fwd _)
      (ge_scalar (fwd 0) _) (ge_scalar (fwd 0) _) h.all h.ideal
      (hu.specialize h a cmp i hi) (hu.specialize h a cmp j hj)
  · intro T z ε hx hp m hm o ho
    obtain ⟨i,j,hi,hj,rfl,g⟩ := hv m hm
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at ho
    have hu' := hu.track T z ε hx hp
    have closer (s) (hs : d.Near o.r s) :
        |log s - (z + log L)| ≤ ε-4*d.eta*L := by
      cash only [hL,d.pos,ho,log_near hd small o.pos hs]
    exact g.localize hd (fwd _) (fwd _) (T.all _ _) (fun s t e a b =>
      ⟨_,_, T.all i s.r,T.all j t.r,T.prod_eq rfl e,
        hu' i hi s (closer _ a),hu' j hj t (closer _ b)⟩)

open Encoder Game

/-- Realize the row. -/
theorem make (G : Game K) [G.Live] {z : Zoom K} {g C w : ℝ} {x p : G.Signal}
    (fuel : Fuel z C) (hx : Width z w x) (hp : Width z w p)
    (hg : 32 ≤ g)
    (L : ℕ) (dyadic : ∃ k : ℕ, L = 2^k) :
    G.Win (4*L*exp (-g)) (fun U =>
      ∃ y : ℕ → G.Signal,
        (∀ i, i ≤ L → Width z (L*w + (L-1)*(2*C*g)) (y i)) ∧
        ∀ v ∈ U, Row L (exp (-g)) (v.e x) (v.e p) (fun i => v.e (y i))) := by
  have small : exp (-g) ≤ 1/8 := by lcash
  let d : Knife := ⟨1/2,exp (-g),exp_pos _,by cash,by cash⟩
  obtain ⟨k,rfl⟩ := dyadic
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_one,one_mul,sub_self,zero_mul,add_zero]
    exact Win.pure (by positivity) (fun _ =>
      ⟨fun i => if i = 0 then p else x,
       fun i _ => by dsimp only; split; exact hp; exact hx,
       fun _ _ => Row.single (exp_pos _).le (by simp) (by simp)⟩)
  | succ k ih =>
    rw [pow_succ']
    generalize hL : (2:ℕ)^k = L at *
    have pos : 1 ≤ L := hL ▸ Nat.one_le_pow _ _ (by decide)
    refine ih.bind (b := (∑ _i ∈ Finset.range (2*L+1), exp (-g))) ?_ ?_
    · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      cash only [pos,exp_pos (-g)]
    rintro U ⟨u,wid,hrow⟩
    let s := Finset.range (2*L+1)
    have sub (i) (h : i ∈ s) : i - L ≤ L := by
      have := Finset.mem_range.mp h
      omega
    have mem (i) (h : i ≤ 2*L) : i ∈ s := Finset.mem_range.mpr (by omega)
    refine (Win.batchOn (fun i hi =>
      (G.tie fuel (d := d) hg le_rfl
        (wid (min i L) (min_le_right ..)) (wid _ (sub i hi))).win)).map ?_
    intro V h vu
    choose! v wv hv using h
    refine ⟨v,fun i hi => (wv i (mem i hi)).mono (by cash),?_⟩
    intro t ht
    exact Row.double (d := d) (hrow t (vu ht)) pos (fun _ => t.pos _) rfl small (fun i hi =>
      ⟨min i L, i-L, min_le_right .., sub i (mem i hi), by omega,hv i (mem i hi) t ht⟩)

end Crown
end OAI.NumberTheory.RankCircuits.Sharp
