module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Finger
public import OAI.NumberTheory.Langlands.LatticeModifications.Vox.Merchant
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Vendor

/-!
# Recital

Assembly of the oscillators into a switch. Mounted probe estimate,
for a sample near this or any other packet in the tile.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin
open FieldSetup Rates Mesh Real

/-- Piecewise linear response from `f` to `e` in gauge units. -/
def hinge {I : Type} [Fintype I] (slope f e : I → ℝ) :=
  ∑ i, slope i * min (e i - f i) 0

lemma hinge_self {I : Type} [Fintype I] (slope f : I → ℝ) :
    hinge slope f f = 0 := by simp [hinge]

def Organ.slope {x : Chip} {m : Micro} (o : Organ x m)
    {Leg : Type} (c : ClockData Leg) (t : c.Color) (i : c.Osc) :=
  o.scale * clock c t i

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {x : Chip}

variable {A : Show q s t m u}

structure Recital (A : Show q s t m u) (D : Vox R p C) (x : Chip) where
  ticket (i) : Ticket m u (A.pipe i)
    (Hall S D (j := (none : m.Leaf)) (osc S.chassis i))
  admit (i) : A.Admit D x (j := none) (osc S.chassis i) i (ticket i)
  card : (Fintype.card S.clock.Osc : ℝ) ≤ m.shoe

namespace Recital

variable (T : Recital A D x) (o : Organ x m) (f : S.clock.Osc → ℝ)

def switch : Switch S.chassis R D.geo m (o.equivCounts S.clock.Osc) where
  axis := Function.Embedding.refl _
  chord i j := (T.ticket i).chord (o.key u (f i) j)

def intercept := ∑ i, o.vote * (T.ticket i).intercept (f i)

variable {f}

lemma good (hf : u • f ∈ A.rows) : (T.switch o f).Good where
  pos _ := o.n_pos
  chord i j := (Show.plays i hf j).good (T.ticket i)

lemma intercept_le (hf : u • f ∈ A.rows) :
    T.intercept o f ≤ u / m.lg := by
  calc
    _ ≤ ∑ _i : S.clock.Osc, o.vote * (u * m.lg^110) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((T.ticket i).intercept_le hf) o.vote_pos.le
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      growth [A.hu,A.hm,T.card,o.vote_bounds]

variable {o} {k : o.Keys S.clock.Osc} {d e : S.clock.Osc → ℝ} {y : q.Pair}

lemma fit (hf : u • f ∈ A.rows)
    (hd : o.Press u f k d) (hy : A.Test y d True)
    (hc : D.ClearSong x (song s t (m := m) none y)) :
    (T.switch o f).Fit x o.a k (voice D s t none y) where
  pos i j h := (Show.plays i hf j).pos (T.admit i hy hc) (Organ.key_before A.hu (hd i) h)
  neg i j h := (Show.plays i hf j).neg (T.admit i hy hc) (Organ.key_after A.hu (hd i) h)

variable {T} {b : EN.State D.geo (S.chassis.leafLab R x m none)}

lemma short (hf : u • f ∈ A.rows)
    (hb : (T.switch o f).Mount x b) :
    dist 0 b ≤ u / (m.M * m.lg^100) := by
  have hu := A.hu
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_comm,hb.norm]
  let c := o.wt / m.M^2 / o.n
  have nn := o.pos
  have hc : 0 ≤ c := by have := o.wt_pos; unfold c; positivity
  calc
    _ ≤ ∑ _i : S.clock.Osc, ∑ _j : Fin o.n, c * (m.lg^7 * (u*m.lg))^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ _) hc
      exact ((Show.plays i hf j).short (T.ticket i)).trans
        (mul_le_mul_of_nonneg_left (A.cap_le i le_rfl _) (by positivity))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,c]
      growth [hu,A.hm,nn,T.card,o.wt_bounds]

omit [GenericKit] in
private lemma average {exact : Prop} {a err : ℝ} {v : Fin o.n → ℝ}
    (h : ∀ i, Price exact err a (v i)) :
    Price exact (o.vote * err) (o.vote * a) (∑ i, o.vote / o.n * v i) := by
  have r := Price.sum (s := Finset.univ) (fun i _ =>
    (h i).mul (div_nonneg o.vote_pos.le o.pos.le))
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,mul_div_cancel₀ _ o.pos.ne'] using r

/-- Price at a sample near any packet. -/
lemma price (hf : u • f ∈ A.rows)
    (hb : (T.switch o f).Mount x b) {exact}
    (hd : o.Press u e k d) (hy : A.Test y d exact)
    (hc : D.ClearSong x (song s t (m := m) none y)) :
    Price exact (u/m.M)
      (T.intercept o f + u * hinge (o.slope S.clock t) f e)
      (beta (D.songDir x (song s t none y)) 0 b) := by
  let v : Vibe _ _ _ m none := voice D s t none y
  change Price _ _ _ (beta (v.voltage x).dir 0 b)
  rw [hb.cash,intercept,hinge,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (Price.sum (e := fun _ => o.vote * (u/m.M + dull m u)) ?_).mono ?_
  · intro i _
    have sl : o.slope S.clock t i = o.vote * (A.pipe i).width := by
      rw [A.pipe_width,Organ.slope,Organ.scale]; ring
    rw [sl,mul_assoc o.vote,mul_left_comm u o.vote,← mul_add]
    apply average
    intro j
    exact ((T.ticket i).bill_near A.hu (Organ.finger_near A.hu (hd i))
      (Organ.key_near A.hu j) (A.pipe_thin i) _).trans
      ((Show.plays i hf j).price (T.admit i hy hc))
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    growth unfold [dull] [A.hm,A.hu,T.card,o.vote_bounds]

end Recital

open Traj

lemma recital [HaveKinematics] (o : Organ x m)
    (own : ∀ i, A.Owned i) (tr : D.choir.Trades D.tuner S.chassis m)
    (card : (Fintype.card S.clock.Osc : ℝ) ≤ m.shoe) :
    Nonempty (Recital A D x) := by
  have bs : m.ordinaryBlur ≤ m.oscBlur := by
    have h : m.lg ^ (5.5 : ℝ) ≤ m.lg^6 := by growth [A.hm]
    have : 0 < log 2 := log_pos (by norm_num)
    unfold Micro.ordinaryBlur Micro.oscBlur Speed.dyad
    gcongr
    norm_num
  have amp : m.M⁻¹ ≤ x.amp m := by growth [A.hm,o.chip]
  have wt : m.M⁻¹ ≤ o.wt := by growth [A.hm,o.wt_bounds]
  choose t h using (fun i => A.ticket (k := none) tr x (osc S.chassis i) i (own i)
    rfl rfl (j := 0) rfl ⟨le_rfl,by positivity⟩ rfl (σ := m.oscBlur) rfl bs amp wt A.reed_ok)
  exact ⟨⟨t,h,card⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
