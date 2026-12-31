module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Stage.Hammer
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Tine

/-!
# How to turn a digit using ghost displacements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open MGL Wall Gale TurnPlan
open Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

abbrev interval (p : Nat.Primes) := Real.log p.val

lemma interval_pos (p : Nat.Primes) : 0 < interval p :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

lemma tide_mul {t s : ℝ} {x y : WI p} (hx : x ∈ iDep p t) (hy : y ∈ iDep p s) :
    x*y ∈ iDep p (t+s) := by
  rw [iDep,Tags.mem_integralDepth_iff_mer] at hx hy ⊢
  rw [map_mul,neg_add,Real.exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)

def backbeat (d : a.Tuple) : a.Tuple := fun n => d n - interval p

structure Leap (t : ℝ) (i : a.Key) (j : Fin (a.width i)) (d e : a.Tuple) : Prop where
  pre : Mono t i d
  after : Mono t i e
  low : Pos (backbeat d)
  rise : d ≤ e
  jump : atPitch e i j ≤ atPitch d i j + interval p
  other : ∀ n ≠ j, atPitch e i n ≤ atPitch d i n
  tail : ∀ n > j, atPitch e i n ≤ atPitch d i j

namespace Chroma

/-- The [τ] of β=p−[τ]. -/
abbrev tone : WI p := keycap p c.τ

lemma norm_τ_pow (n : ℕ) :
    ‖c.τ^n‖ = Real.exp (-(n * interval p)) := by
  rw [norm_pow,c.τnorm, ← mul_neg,Real.exp_nat_mul,Real.exp_neg,interval,
    Real.exp_log (by exact_mod_cast p.prop.pos)]

lemma tone_bound (n : ℕ) : c.tone ^ n ∈ iDep p (n * interval p) := by
  rw [tone, keycap, ← map_pow]
  exact (keycap_depth ..).mpr (c.norm_τ_pow n).le

lemma tone_mem : c.tone ∈ iDep p (interval p) := by simpa using c.tone_bound 1

lemma tone_dvd {n : ℕ} (hp : 0 < n * interval p) {x} (hx : x ∈ iDep p (n * interval p)) :
    c.tone ^ n ∣ x := by
  rw [tone,keycap, ← map_pow]
  exact Stopper.dvd ⟨hp,_,c.norm_τ_pow n⟩ hx

lemma tweak (i) : p.val - c.base i ∈ iDep p (interval p) := by
  unfold base
  split
  · simp
  · rw [c.βeq,sub_sub_cancel]; exact c.tone_mem

def Pure (t : ℝ) (i : a.Key) : Prop :=
  ∀ x ∈ safe p t, c.Ghost t i (c.base i ^ a.width i * x)

/-- A displacement is singable if ghost modulo the register. -/
def Sings (t : ℝ) (i : a.Key) (e : a.Tuple) (x : WI p) : Prop :=
  ∃ y, c.Ghost t i y ∧ y-x ∈ c.register e i

def Rings (t : ℝ) (i : a.Key) (j : Fin (a.width i)) (d e : a.Tuple) : Prop :=
  ∃ n : ℕ, atPitch d i j = n * interval p ∧
    c.Sings t i e (c.base i ^ j.val * c.tone ^ n)

variable {t : ℝ} {i : a.Key} {j : Fin (a.width i)} {d e : a.Tuple}

lemma strip (i : a.Key) {x} (h : ‖pitch p x‖ ≤ Real.exp (-(interval p))) :
    ∃ y, x - c.base i * y ∈ iDep p (interval p) := by
  have peel : (p.val : WI p) ∣ x - keycap p (pitch p x) := by
    change (p.val : WI p) ∣ x - WittVector.teichmuller p.val (x.coeff 0)
    simpa [WittVector.digit_zero_eq] using WittVector.dvd_sub_sum x 1
  obtain ⟨y,eq⟩ := peel
  refine ⟨y,?_⟩
  rw [show x-c.base i*y = keycap p (pitch p x) + (p.val-c.base i)*y by
    rw [sub_mul, ← eq]; ring]
  exact add_mem ((keycap_depth ..).mpr h) (Ideal.mul_mem_right _ _ (c.tweak i))

variable {c}

lemma carry (h : Leap t i j d e) (hc : c.Pure t i) {v}
    (hv : v ∈ iDep p (atPitch d i j)) :
    ∃ r, c.Ghost t i r ∧ c.base i ^ (j.val + 1) * v + r ∈ c.register e i := by
  rcases Nat.eq_or_lt_of_le j.isLt with eq|lt
  · have hr := hc (-v) (Tags.integralDepth_antitone (h.pre.lower _) (neg_mem hv))
    rw [show j.val + 1 = _ from eq]
    refine ⟨_,hr,?_⟩
    rw [mul_neg,add_neg_cancel]; exact zero_mem _
  · refine ⟨0,.zero ..,?_⟩
    rw [add_zero]
    let m : Fin (a.width i) := ⟨_,lt⟩
    exact c.digit m (Tags.integralDepth_antitone (h.tail m (Nat.lt_succ_self _)) hv)

lemma close (h : Leap t i j d e) (hc : c.Pure t i) {v}
    (hv : v ∈ iDep p (atPitch d i j)) {x} (hx : ‖pitch p x‖ ≤ Real.exp (-(interval p))) :
    ∃ r, c.Ghost t i r ∧ c.base i ^ j.val * (v*x) + r ∈ c.register e i := by
  obtain ⟨y,hy⟩ := c.strip i hx
  obtain ⟨r,hr,g⟩ := carry h hc (Ideal.mul_mem_right y _ hv)
  refine ⟨_,hr,?_⟩
  have v' := Tags.integralDepth_antitone h.jump (tide_mul hv hy)
  convert add_mem (c.digit j v') g using 1
  ring

lemma inside (h : Leap t i j d e) (hc : c.Pure t i)
    {x v z} (hv : v ∈ iDep p (atPitch d i j))
    (hs : c.Sings t i e (c.base i ^ j.val * v))
    (hx : x - c.base i ^ j.val * (v*z) ∈ c.register e i)
    {n : ℕ} {r} (good : ‖pitch p (z+r+(n : WI p))‖ ≤ Real.exp (-(interval p))) :
    ∃ r', c.Ghost t i r' ∧ x + c.base i ^ j.val * (v*r) + r' ∈ c.register e i := by
  obtain ⟨g,hg,gg⟩ := hs
  obtain ⟨r',hr',e'⟩ := close h hc hv good
  refine ⟨_,hr'.add (hg.mul_nat n),?_⟩
  convert add_mem (add_mem hx e') (Ideal.mul_mem_left _ (n : WI p) gg) using 1
  ring

end Chroma

variable {c} {t : ℝ} {i : a.Key} {j : Fin (a.width i)} {d e : a.Tuple}

lemma Stage.ring_le (g : a.Stage) (hz : TagSynch t g.z c.z)
    (h : Leap t i j d e) (hc : c.Pure t i) (hr : c.Rings t i j d e) :
    (p.val - 1) * (g.score c e - g.score c d) ≤
      g.score c d - g.score c (backbeat d) := by
  obtain ⟨n,eq,hs⟩ := hr
  have hp := interval_pos p
  have hd : interval p < atPitch d i j := sub_pos.mp (h.low (some ⟨i,j⟩))
  let v := c.tone ^ n
  have hv : v ∈ iDep p (atPitch d i j) := eq.symm ▸ c.tone_bound n
  have pp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  let lo := g.score c (backbeat d) + g.floor
  let hi := g.score c e + g.floor
  suffices (lo + (p.val - 1)*hi) / p.val - g.floor ≤ g.score c d by
    rw [sub_le_iff_le_add,div_le_iff₀ pp] at this
    dsimp [lo,hi] at this
    linarith
  have down : backbeat d ≤ d := fun _ => sub_le_self _ hp.le
  apply g.bound
  intro w hw b x hx
  rw [sub_add_cancel]
  obtain ⟨u,hu,hxu⟩ := Chroma.split j h.other (hx i)
  obtain ⟨z,rfl⟩ : v ∣ u := c.tone_dvd (eq ▸ hp.trans hd) (eq ▸ hu)
  apply g.hammer hw b (hx.soft h.pre.deep) i (c.base i ^ j.val) z hv hp hd
  · exact add_le_add_left (g.mono c h.low (fun _ => down.trans h.rise _)) _
  · intro r hr
    exact g.paid h.low hw b ((hx.down (fun _ => down _)).add (c.in_spot (c.digit j hr)))
  · intro r n good
    obtain ⟨r',hr',win⟩ := Chroma.inside h hc hv hs hxu good
    have hnew : c.In d (x + spot i (c.base i ^ j.val * (v*r))) :=
      hx.add (c.in_spot (c.digit j (Ideal.mul_mem_right _ _ hv)))
    exact g.relay hz h.after (hnew.small h.pre) (hnew.away h.pre)
      hr' (by simpa only [Pi.add_apply,spot,ite_true] using win) hw b

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
