module
-- OAI.NumberTheory.EllipticRank: generalize leak to allow a paired variable, use generic ticket.

public import OAI.NumberTheory.RankCircuits.Leaf.Sample
public import OAI.NumberTheory.RankCircuits.Leaf.Entropy
public import OAI.NumberTheory.RankCircuits.Ramp.Wrap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf.Chill
open Ramp
variable {n : ℕ}

structure Setup (n h L m : ℕ) (σ R ε : ℝ) : Prop where
  pos : 0 < σ
  coarse : σ ≤ h
  divides : h ∣ n
  fine : 0 < m
  fits : h ≤ L*m
  radius : 0 < R
  code : 2*R < L
  small : R*σ + m < n / 2
  tolerance : (2*R + m/σ)*(m/σ) ≤ ε

def patch (h m : ℕ) (x : ZMod n) := (x.val % h) / m

def mark (h : ℕ) (x : ZMod n) : ZMod n := h * ((x.val / h : ℕ) : ZMod n)

def mid (h m : ℕ) (x : ZMod n) : ZMod n := mark h x + m * patch h m x

variable [NeZero n]

theorem same_mark {h : ℕ} (p : 0 < h) : Same (@mark n h) (fun x => x.val / h) := by
  have e (x : ZMod n) : (mark h x).val = h * (x.val / h) := by
    rw [mark,← Nat.cast_mul,ZMod.val_natCast_of_lt]
    exact (Nat.mul_div_le ..).trans_lt x.val_lt

  exact ⟨fun x y k => by dsimp at k; rw [mark,mark,k],
    fun x y k => mul_left_cancel₀ p.ne' (by rw [← e,← e,k])⟩

variable {h L m : ℕ} {σ R ε : ℝ}
variable (g : Setup n h L m σ R ε)
include g

omit [NeZero n] in
theorem h_pos : 0 < h := Nat.cast_pos.mp (g.pos.trans_le g.coarse)

theorem mid_close (x : ZMod n) : ∃ w : ℝ, Covers (x - mid h m x) w ∧ |w| ≤ m := by
  let d := x.val % h % m
  have e : d + (h*(x.val/h) + m*patch h m x) = x.val := by
    unfold d patch
    rw [add_comm (h*_ : ℕ),← add_assoc,Nat.mod_add_div,Nat.mod_add_div]
  have e' := congrArg (Nat.cast (R:=ZMod n)) e
  push_cast at e'
  refine ⟨d,⟨d,?_,by simp⟩,?_⟩
  · rw [Int.cast_natCast,sub_eq_iff_eq_add]
    exact (e'.trans (ZMod.natCast_zmod_val _)).symm
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Nat.mod_lt _ g.fine).le

omit [NeZero n] in
def code (x : ZMod n) : Fin L :=
  ⟨patch h m x,(Nat.div_lt_iff_lt_mul g.fine).mpr
    ((Nat.mod_lt _ (h_pos g)).trans_le g.fits)⟩

def ticket (z : ZMod n) (b : |torLift z| ≤ R*σ) : Fin L :=
  ⟨⌊(torLift z + R*σ) / h⌋₊, by
    have p : 0 < (h:ℝ) := g.pos.trans_le g.coarse
    rw [Nat.floor_lt (div_nonneg (by linarith [(abs_le.mp b).1]) p.le),div_lt_iff₀ p]
    nlinarith [(abs_le.mp b).2,g.code,g.coarse,g.pos,g.radius]⟩

omit [NeZero n] in
theorem decode {x y z w : ZMod n} (a b)
    (eq : mid h m x + z = mid h m y + w)
    (c : code g x = code g y)
    (t : ticket g z a = ticket g w b) :
    (mark h x,z) = (mark h y,w) := by
  have k : mark h x + z = mark h y + w := by
    have c : patch h m x = patch h m y := congrArg Fin.val c
    rw [mid,mid,c,add_right_comm _ _ z,add_right_comm _ _ w] at eq
    exact add_right_cancel eq
  have f := congrArg (ZMod.castHom g.divides (ZMod h)) k
  simp only [mark,map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_add] at f
  have d : (h : ℤ) ∣ z.valMinAbs - w.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    rw [← map_intCast (ZMod.castHom g.divides (ZMod h)),
      ← map_intCast (ZMod.castHom g.divides (ZMod h)) w.valMinAbs,
      ZMod.coe_valMinAbs,ZMod.coe_valMinAbs]
    exact f

  have p : 0 < (h:ℝ) := g.pos.trans_le g.coarse
  have bound (s : ZMod n) (u : |torLift s| ≤ R*σ) :
      (ticket g s u).val * (h:ℝ) ≤ torLift s + R*σ ∧
      torLift s + R*σ < ((ticket g s u).val + 1)*(h:ℝ) :=
    ⟨(le_div_iff₀ p).mp (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp u).1]) p.le)),
     (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)⟩
  have l : |torLift z - torLift w| < h := by
    have v := bound z a
    rw [t] at v
    rw [abs_lt]
    constructor <;> linarith [bound w b]
  unfold torLift at l
  have e := ZMod.injective_valMinAbs (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd d (by exact_mod_cast l)))
  subst w
  rw [add_right_cancel k]

omit [NeZero n] in
theorem cost_jump {z : ZMod n} (low : |torLift z| ≤ R*σ)
    {y : ZMod n} {r : ℝ} (c : Covers (y-z) r) (b : |r| ≤ m) :
    (torLift y / σ)^2 ≤ (torLift z / σ)^2 + ε := by
  have k : Covers y (torLift z+r) :=
    (add_sub_cancel z y ▸ (covers_lift z).add c)
  rw [k.small (((abs_add_le ..).trans (add_le_add low b)).trans_lt g.small),add_div]

  have u : |torLift z / σ| ≤ R := by rwa [abs_div,abs_of_pos g.pos,div_le_iff₀ g.pos]
  have v : |r / σ| ≤ m/σ := by
    rw [abs_div,abs_of_pos g.pos]; exact div_le_div_of_nonneg_right b g.pos.le
  have k : (2*(torLift z / σ) + r / σ)*(r / σ) ≤ (2*R + m/σ)*(m/σ) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      refine mul_le_mul ?_ v (abs_nonneg _) (by have := g.radius; have := g.pos; positivity)
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr)
  linarith only [k.trans g.tolerance]

def cost (σ : ℝ) (x y : ZMod n) := (torLift (y-x) / σ)^2
def bad (σ R : ℝ) (z : ZMod n) := ¬ |torLift z| ≤ R*σ
def tailCut (n : ℕ) (R : ℝ) := n * Real.exp (-(R^2))

theorem low_tail (x : ZMod n) :
    (gibbs (cost σ x)).event (fun y => bad σ R (y-x)) ≤ tailCut n R := by
  have k := gibbs_tail (c:=cost σ x) (u:=x) (by simp [cost,torLift]) (R^2)
  rw [Nat.card_eq_fintype_card,ZMod.card] at k
  refine le_trans (Prob.event_mono _ ?_) k
  intro y p
  change _ ≤ (_ / σ)^2
  rw [← sq_abs (_ / σ)]
  apply pow_le_pow_left₀ g.radius.le
  rw [abs_div,abs_of_pos g.pos, le_div_iff₀ g.pos]
  exact (not_le.mp p).le

theorem mid_tv (x : ZMod n) :
    (gibbs (cost σ (mid h m x))).tv (gibbs (cost σ x)) ≤ ε + tailCut n R := by
  obtain ⟨r,c,u⟩ := mid_close g x
  have e : 0 ≤ ε := le_trans (by have := g.pos; have := g.radius; positivity) g.tolerance
  refine (tv_gibbs _ _ (Equiv.refl _) e (fun y => bad σ R (y-mid h m x)) (fun y => bad σ R (y-x))
    ?_ ?_).trans (add_le_add le_rfl (max_le (low_tail g _) (low_tail g _)))
  · intro y k
    change cost σ x y ≤ _
    unfold cost
    refine cost_jump g (not_not.mp k) (r:=-r) ?_ (by rwa [abs_neg])
    convert c.neg using 1
    abel
  · intro y k
    change cost σ (mid h m x) y ≤ _
    unfold cost
    refine cost_jump g (not_not.mp k) ?_ u
    convert c using 1
    abel

omit [NeZero n] g in
private theorem tv_dump {A : Type} (p : Prob A) (f : A → A) (B : A → Prop)
    (k : ∀ x, ¬ B x → f x = x) :
    (p.map f).tv p ≤ p.event B := by
  classical
  apply Prob.tv_le
  intro s
  rw [Prob.event_map,Prob.event_eq,Prob.event_eq,Prob.event_eq,← Prob.avg_sub]
  apply p.avg_mono; intro x
  by_cases b : B x
  · rw [ite_eq_left b]; split_ifs <;> norm_num
  · rw [ite_eq_right b,k x b, sub_self]

open scoped Classical

def dump (σ R : ℝ) (x : ZMod n) := if bad σ R x then 0 else x

def shard (n : ℕ) [NeZero n] (T : Type) [Finite T] [Nonempty T] (σ R : ℝ) (b : T) : ZMod n :=
  dump σ R ((gibbs (cost σ 0)).sample b)

variable (T : Type) [Finite T] [Nonempty T]

theorem shard_small (b : T) : |torLift (shard n T σ R b)| ≤ R*σ := by
  unfold shard dump
  split
  · simpa [torLift] using mul_nonneg g.radius.le g.pos.le
  · rename_i k; exact not_not.mp k

theorem shard_tv (x : ZMod n) :
    (law (fun b => mid h m x + shard n T σ R b)).tv (gibbs (cost σ x)) ≤
      ((n:ℝ)/(Nat.card T) + tailCut n R) + (ε + tailCut n R) := by
  let q := gibbs (@cost n σ 0)
  have k : (law (shard n T σ R)).tv q ≤ (n:ℝ)/(Nat.card T) + tailCut n R := by
    apply le_trans (Prob.tv_triangle _ (q.map (dump σ R)) _)
    apply add_le_add
    · let f := fun b : T => q.sample b
      apply (Prob.tv_map (law f) q _).trans
      rw [Prob.tv_comm]
      simpa [Nat.card_eq_fintype_card,ZMod.card]
        using q.tv_sample (P:=T)
    · refine (tv_dump q _ (bad σ R) (fun x k => ite_eq_right k)).trans ?_
      simpa using low_tail g 0

  have hnoise : noise q (mid h m x) = gibbs (cost σ (mid h m x)) := by
    unfold q
    rw [noise_gibbs]
    congr 1; funext; simp [cost]
  refine (Prob.tv_triangle ..).trans (add_le_add ?_ (mid_tv g x))
  rw [← hnoise]
  exact (Prob.tv_map (law (shard n T σ R)) q _).trans k

omit [NeZero n] g in
private theorem viaHint {P A B D : Type} [Finite P] [Nonempty P] [Finite D]
    (X : P → A) (Y : P → B) (C : P → D)
    (k : ∀ s t, C s = C t → (X s = X t ↔ Y s = Y t)) :
    H (fun s => (X s,Y s)) ≤ H X + Real.log (Nat.card D) ∧
    H (fun s => (X s,Y s)) ≤ H Y + Real.log (Nat.card D) := by
  constructor
  · refine le_trans (Factors.H_le ?_) ((H_pair_le X C).trans (add_le_add le_rfl (H_le_log_card _)))
    intro s t e; obtain ⟨a,b⟩ := Prod.mk.inj e; exact Prod.ext a ((k s t b).mp a)
  · refine le_trans (Factors.H_le ?_) ((H_pair_le Y C).trans (add_le_add le_rfl (H_le_log_card _)))
    intro s t e; obtain ⟨a,b⟩ := Prod.mk.inj e; exact Prod.ext ((k s t b).mpr a) a

theorem leak {P A : Type} [Finite P] [Nonempty P] (a : P → A) (x : P → ZMod n) (b : P → T) :
    let z s := shard n T σ R (b s)
    let X s := (a s, mid h m (x s) + z s)
    let Y s := ((a s,mark h (x s)),z s)
    let W s := (X s,Y s)
    2*(H W - H X + (H W - H Y)) ≤ 4 * Real.log ((L:ℝ)*L) := by
  intro z X Y W
  let C s := (code g (x s), ticket g (z s) (shard_small g T (b s)))
  have c := viaHint X Y C (by
    intro s t e
    obtain ⟨c,d⟩ := Prod.mk.inj e
    constructor
    · intro u
      obtain ⟨e,f⟩ := Prod.mk.inj u
      obtain ⟨r,s⟩ := Prod.mk.inj (decode g _ _ f c d)
      exact Prod.ext (Prod.ext e r) s
    intro u
    obtain ⟨u,v⟩ := Prod.mk.inj u
    obtain ⟨r,u⟩ := Prod.mk.inj u
    unfold X mid
    rw [r,u,v,show patch h m (x s) = patch h m (x t) from congrArg Fin.val c])
  rw [Nat.card_prod,Nat.card_fin,Nat.cast_mul] at c
  unfold W; linarith

end OAI.NumberTheory.RankCircuits.Leaf.Chill
