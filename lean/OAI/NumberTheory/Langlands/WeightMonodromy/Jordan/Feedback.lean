module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voice.Bounce

/-!
# Line leakage

From `Bounce` and the shows played, we set up immediate and distant
finite-slot families of boxes, with a return. Small-scale vectors obeying
these constraints are forced to have zero reading along a row of interest.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open NumberField Filter Polynomial ArithmeticGeometry.Langlands.Word

variable {G E K ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [Fintype ι]
  {S : Script G E} {V : Voice S K ι}

namespace Feedback

open ArithmeticGeometry.Langlands

abbrev Slots (m : ℕ) := Bool × Fin (m+1)

def wait (k : ℕ) : Bool → ℕ
  | false => 0
  | true => k

variable (hv : V.Good)
variable {b : Board} {m k n t : ℕ} {r : ℝ} {p : E[X]}

section

variable {Q : Show G b} {slots coarse fine : ℕ} {cap : ℝ}
  (play : Q.Plays S n slots coarse fine cap)
  (fits : m+k ≤ slots)

def pair : Family b (Slots m) :=
  play.family none (fun j ↦ j.2.val + wait k j.1) (by rintro ⟨_|_,i⟩ <;> simp [wait] <;> omega)

structure Score (S : Script G E) (m n : ℕ) (r : ℝ) (p : E[X]) : Prop where
  whole : Whole p
  degree : p.natDegree ≤ m
  rate : r * (S.loss m * volume p) ≤ start n

include hv in
theorem heard
    (hr : 0 ≤ r) (hc : 0 ≤ cap) (ft : t ≤ fine)
    (hp : Score S m n r p)
    {o : b.O (pair play fits).base} {g} (hg : Q.atOrbit o g)
    {seed x} (hx : x ∈ ((V.mic t).calls Q seed r).feasible
      (V.c.red t) (pair play fits) o)
    (σ : Bool) :
    ∃ z, V.Heard p (start n * cap * S.speed ^ wait k σ) (S.w ^ wait k σ * g) x z := by
  let g' := S.w ^ wait k σ * g
  let s := S.speed ^ wait k σ
  have pos : 0 ≤ s := pow_nonneg S.speed_pos.le _
  have h (j : ℕ) (hj : j ≤ m) : InBox (V.c.red t) (r * cap * (S.loss m * s))
      (V.reply g' j x) := by
    rw [← hv.reply, show S.w ^ j * g' = S.w ^ (j + wait k σ) * g by
      rw [pow_add, mul_assoc]]
    refine ((hv.mic ft).slot play hr hg hx (σ, ⟨j,Nat.lt_succ_iff.mpr hj⟩)).mono ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Script.speed_le hj) pos)
      (mul_nonneg hr hc)
  choose! w eq bd using h
  refine ⟨hp.whole.melody w, Voice.Lifts.note hv hp.whole eq hp.degree, ?_⟩
  refine le_trans (hp.whole.bound bd hp.degree) ?_
  rw [show r * cap * (S.loss m * s) * volume p =
    r * (S.loss m * volume p) * cap * s by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp.rate hc) pos

end

variable {a : Board} {s l : ℕ}

/-- A return forcing small-scale leakage of a row. -/
def Leak (V : Voice S K ι) (p : E[X]) (m : ℕ)
    (hs : s ≤ l) (link : Link a b) (F : Calls a ι (Word K s)) (H : Calls b ι (Word K l)) :
    Prop :=
  ∃ (fam : Family a (Slots m)) (fam' : Family b (Slots m))
    (ret : Two.Return V.c V.v hs link H fam fam'),
    ∀ o, ∃ g : G, ∀ u ∈ F.feasible (V.c.red s) fam o,
      InBox (V.c.red s) ret.r (ret.row o ⬝ᵥ u) → V.note p s g ⬝ᵥ u = 0

include hv

theorem leak {coarse fine fine' D : ℕ}
    {link : Link a b} {P : Show G a} {Q : Show G b}
    (small : P.Plays S n m coarse fine (slim n))
    (large : Q.Plays S n (m + 2^n) coarse fine' (S.speed ^ (D*n)))
    (twin : Show.Twin S (D*n) link P Q)
    (hs : s ≤ l) (fs : s ≤ fine) (fl : l ≤ fine') (hr : 0 ≤ r)
    {q} (hp : Score S m n r p) (hq : Score S m n r q)
    (bounce : V.Bounce p q D n s l) (seed : ι → G) :
    Leak V p m hs link ((V.mic s).calls P seed r) ((V.mic l).calls Q seed r) := by
  obtain ⟨radius,nonneg,back,zero⟩ := bounce
  obtain ⟨map,matched,move⟩ := twin.late
  have fits : m+0 ≤ m := le_rfl
  have hc : 0 ≤ S.speed ^ (D*n) := pow_nonneg S.speed_pos.le _
  let row (o : a.O (P.slot none 0)) := V.note p s (S.w ^ (D*n) * P.pick o)
  have lifts (o u) (hu : u ∈ ((V.mic l).calls Q seed r).feasible
      (V.c.red l) (pair large le_rfl) o) :
      InBox (V.c.red s) radius (row (map o) ⬝ᵥ (Word.reduce hs ∘ u)) := by
    obtain ⟨g,hg⟩ := Q.orbit_surj o
    obtain ⟨x,hx⟩ := heard hv large le_rfl hr hc fl hp hg hu false
    obtain ⟨y,hy⟩ := heard hv large le_rfl hr hc fl hq hg hu false
    obtain ⟨x',hx'⟩ := heard hv large le_rfl hr hc fl hp hg hu true
    obtain ⟨y',hy'⟩ := heard hv large le_rfl hr hc fl hq hg hu true
    simp only [wait,pow_zero,one_mul,mul_one] at hx hy
    refine ⟨x,?_,back hx hy hx' hy'⟩
    unfold row
    rw [hv.note_close hp.whole (D*n)
      ((hv.orbit_close small (P.pick_spec _) (move o g hg)).trans (grain_le fs))]
    rw [mul_inv_cancel_left, ← Voice.reduce_note_dot, ← hx.eq]
    rfl
  refine ⟨pair small fits, pair large le_rfl,
    ⟨map, matched, row, fun _ ↦ mask_pad .., radius, nonneg, lifts⟩,
    fun o ↦ ⟨P.pick o,fun u hu hx ↦ ?_⟩⟩
  obtain ⟨z,hz⟩ := heard hv small fits hr (slim_pos _).le fs hp (P.pick_spec o) hu false
  simp only [wait,pow_zero,one_mul,mul_one] at hz
  obtain ⟨x,eq,bd⟩ := hx
  have le := mul_le_of_le_one_right (show 0 ≤ start n by unfold start; positivity) (slim_le n)
  have zz := zero (hz.mono le) ⟨eq,bd⟩
  rw [← hz.eq,zz,map_zero]

end Feedback
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
