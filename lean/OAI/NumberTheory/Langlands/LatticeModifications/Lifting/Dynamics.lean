module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Close
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Three
public import OAI.NumberTheory.Langlands.Shell

/-!
# Single-image dynamics

From the two forms and evaluation data to Trial via three heat runs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith Walk

variable {R : Arith} {X : R.G} {T : R.C}

/-- Evaluation orbit, used only within one kin class. -/
structure Orbit (v : R.Place) (W : Form X) (T : R.C) where
  q (A : Shell X) : Mor A.obj T
  compat {A B : Shell X} : Kin v W A.form → Kin v W B.form →
    ∀ i, A.map B i = aid X → i ≫ₐ q B = q A

variable {v : R.Place} {W : Form X} {O : Orbit v W T}

def Orbit.Acts (O : Orbit v W T) (g : Mor X X) (z : Mor T T) :=
  ∀ ⦃A B : Shell X⦄, Kin v W A.form → Kin v W B.form →
    ∀ i, A.map B i = g → i ≫ₐ O.q B = O.q A ≫ₐ z

/-- Integrally invertible. -/
def HullSteady (L : Form X) (g : IsoA X X) :=
  L.Integral L g.hom ∧ L.Integral L g.inv

theorem HullSteady.shift (v : R.Place) {L : Form X} {g}
    (h : HullSteady L g) (a) : HullSteady (L.shift v a) g :=
  ⟨h.1.shift v le_rfl, h.2.shift v le_rfl⟩

theorem HullSteady.lift {A : Shell X} {g} (h : HullSteady A.form g) :
    ∃ d : IsoA A.obj A.obj, A.map A d.hom = g.hom := by
  obtain ⟨f,ef⟩ := (A.integral ..).mp h.1
  obtain ⟨z,ez⟩ := (A.integral ..).mp h.2
  refine ⟨⟨f,z,A.ext A ?_,A.ext A ?_⟩,ef⟩ <;>
    rw [A.map_seq A A,ef,ez,A.map_aid] <;> simp

variable [Compatible R] {t : R.SlopeTilt} {s : Stride R}

/-- Evaluation and shift data required of the slots. -/
structure Lens (O : Orbit v W T) (g : IsoA X X) (e : IsoA T T)
    (r : Rotor t s T) : Prop where
  unit : v.weight = 1
  total : s.k * R.rank X = weight t T ⊤
  turn : O.Acts g.hom e.hom
  expand : r.Expands e
  rise {A : Shell X} (a : Kin v W A.form) (x : Sb A.obj)
      (h : SlopeGE 0 x.obj) :
    r.up (spot t (O.q A) x) =
      spot t (O.q (A.twist v s.k)) ((tLeft (v.line s.k)).sub x)
  kernel {A : Shell X} (a : Kin v W A.form) (h : HullSteady A.form g) :
    ∃ i, ShortExactA i (O.q (A.twist v s.k)) ∧
      ∀ d, (A.map (A.twist v s.k) i).Sends (dawn A.form d) (dawn A.form d)

variable {g : IsoA X X} {e : IsoA T T} {r : Rotor t s T}

namespace Lens

variable (h : Lens O g e r)
include h

theorem paid {A : Shell X} (a : Kin v W A.form) (l : HullSteady A.form g) (b) :
    Paid t s.k b (O.q (A.twist v s.k)) := by
  obtain ⟨i,w,z⟩ := h.kernel a l
  apply paid_of t w.1 w.2 ?_ (x := R.trunc b A.obj) ?_ ?_
  · rw [A.call_twist h.unit,sub_self]
  · rw [(A.trunc b).sends ((A.twist v s.k).trunc _),Shell.form_twist,
      dawn_shift h.unit, add_sub_cancel_left]
    exact z _
  · rw [A.net_twist_trunc h.unit (add_sub_cancel_left s.k b),sub_self]

theorem full {A : Shell X} (a : Kin v W A.form) (l : HullSteady A.form g)
    (hi : dawn A.form 0 = ⊤) :
    spot t (O.q (A.twist v s.k)) ⊤ = ⊤ := by
  obtain ⟨i,w,_⟩ := h.kernel a l
  rw [spot,AF.sub_top,Mor.push_top]
  exact (t.cut_short w ((A.dawn_top _).mp hi)).3.range

theorem spin {A : Shell X} (a : Kin v W A.form) (l : HullSteady A.form g)
    (x : Sb A.obj) (n : ℕ) :
    ∃ f : Mor A.obj A.obj,
      A.map A f = g.hom ^ n ∧
      (shift t e)^[n] (spot t (O.q A) x) ≤ spot t (O.q A) (f.push x) := by
  obtain ⟨d,hd⟩ := l.lift
  induction n with
  | zero =>
    rw [pow_zero, Function.iterate_zero, id_eq]
    exact ⟨aid _, A.map_aid,by rw [Mor.aid_push]⟩
  | succ n ih =>
    obtain ⟨f,u,i⟩ := ih
    rw [Function.iterate_succ_apply',pow_succ']
    exact ⟨f ≫ₐ d.hom, by rw [A.map_seq A A,u,hd]; rfl,
      ((shift t e).monotone i).trans (Mor.sends_iff_push.mp
        (spot_sends t (Mor.sends_iff_push.mpr (Mor.seq_push ..).ge) (h.turn a a _ hd)))⟩

end Lens

/-- Main (smaller) and auxiliary (larger, shift-stable) forms. -/
structure Relay (O : Orbit v W T) (g : IsoA X X) (e : IsoA T T)
    (r : Rotor t s T) where
  lens : Lens O g e r
  M : Form X
  L : Form X
  kin : Kin v W L
  smaller : M ≤ L
  stable : HullSteady L g
  cage : Caged M
  cage' : Caged L

namespace Relay

variable (h : Relay O g e r)

def F := h.cage.flag
def D := h.cage'.flag

def J (i : ℤ) := mount (h.L.shift v i)
def A (i) := (h.J i).twist v s.k
def y (i) := (h.A i).sat (h.F i)
def shot (i) := spot t (O.q (h.A i)) (h.y i)

theorem J_form (i) : (h.J i).form = h.L.shift v i := Shell.mount_form _
theorem A_form (i) : (h.A i).form = h.L.shift v (i+s.k) := by
  rw [A,Shell.form_twist,J_form,Form.shift_shift]

theorem akin (i) : Kin v W (h.A i).form := by rw [A_form]; exact h.kin.shift _
theorem jkin (i) : Kin v W (h.J i).form := by rw [J_form]; exact h.kin.shift _

theorem astable (i) : HullSteady (h.A i).form g := by rw [A_form]; exact h.stable.shift ..
theorem jstable (i) : HullSteady (h.J i).form g := by rw [J_form]; exact h.stable.shift ..

theorem profile (i) :
    (h.A i).Saturates (h.F i) (h.y i) ∧ SlopeGE s.k (h.y i).obj := by
  have k := (h.A i).profile (L := h.M.shift v (i+s.k))
    (by rw [A_form]; exact Form.shift_mono _ h.smaller le_rfl) s.k
  rw [dawn_shift h.lens.unit, sub_add_cancel_right] at k
  exact k

theorem le {i j : ℤ} (l : i ≤ j) (x : Sb (h.A i).obj)
    (k : (h.A i).fiber x ≤ h.F j) :
    spot t (O.q (h.A i)) x ≤ h.shot j := by
  have c : (h.A i).form ≤ (h.A j).form := by
    rw [A_form,A_form]
    exact Form.shift_mono v le_rfl (by gcongr)
  obtain ⟨f,ef⟩ := ((h.A i).le).mp c
  apply spot_le t _ (O.compat (h.akin i) (h.akin j) _ ef)
  rw [Mor.sends_iff_push,(h.profile j).1.le,(h.A i).fiber_push,ef,Mor.aid_push]
  exact k

open Filter

def G : State (Sb (t.cut T)) where
  toFun := h.shot
  mono' i j l := h.le l _ ((h.profile i).1.fiber.le.trans (h.F.mono l))
  eventually_bot' := by
    filter_upwards [h.F.eventually_bot] with i k
    rw [shot,y,k,spot,Shell.sat,Bundle.sat_bot,AF.sub_bot,Mor.push_bot]
  eventually_top' := by
    filter_upwards [h.F.eventually_top,h.D.eventually_top] with i k d
    rw [shot,y,k,Shell.sat,Bundle.sat_top]
    apply h.lens.full (h.jkin i) (h.jstable i)
    rw [J_form,dawn_shift h.lens.unit,zero_sub]
    exact d

theorem high (i) : SlopeGE s.k (t.window (h.G i)) :=
  spot_high t r.pos _ (h.profile i).2

theorem spin {c : ℤ} (hc : 0 ≤ c) {n : ℕ} (cost : Charge h.F (g.hom ^ n) c)
    (i) : (shift t e)^[n] (h.G i) ≤ h.G (i+c) := by
  obtain ⟨f,d,w⟩ := h.lens.spin (h.akin i) (h.astable i) (h.y i) n
  refine w.trans (h.le (le_add_of_nonneg_right hc) _ ?_)
  rw [(h.A i).fiber_push,d,(h.profile i).1.fiber]
  exact Mor.sends_iff_push.mp (cost i)

theorem climb {c : ℤ} (hc : 0 ≤ c) (cost : Charge h.F g.hom c)
    (i) : r.up (h.G i) ≤ h.G (i+c) :=
  (h.lens.expand _ (h.high i)).trans_le
    (sup_le (h.G.mono (le_add_of_nonneg_right hc))
      (h.spin (n := 1) hc (by rwa [pow_one]) i))

/-- Price with one stride buffer on L. -/
def Swells (z : Mor T T) (c : ℤ) :=
  ∃ f, O.Acts f z ∧ Toll v h.L h.L f (c + s.k) ∧ Charge h.F f c

theorem slow {z c} (u : h.Swells z c) (i) :
    (t.cut.map z).Sends (h.G i) (r.up (h.G (i+c))) := by
  obtain ⟨f,act,fee,flag⟩ := u
  let j := i+c
  let B := (h.A j).twist v s.k
  have k : Kin v W B.form := by unfold B; rw [Shell.form_twist]; exact (h.akin j).shift _
  have l : (h.A i).form.Integral B.form f := by
    unfold B j
    rw [Shell.form_twist,A_form,A_form,Form.shift_shift]
    exact fee.shift (by rw [Int.cast_add]; exact le_of_eq (by ring))
  obtain ⟨g',d⟩ := (Shell.integral ..).mp l
  change (t.cut.map z).Sends (h.shot i) (r.up (h.shot j))
  rw [shot,shot,h.lens.rise (h.akin j) _ ((h.profile j).2.anti r.pos)]
  apply spot_sends _ _ (act (h.akin i) k _ d)
  rw [(h.profile i).1.sends ((h.profile j).1.twist v s.k)]
  exact d.symm ▸ flag i

open Heat

theorem gap (i b : ℤ) :
    delta (h.A i).obj s.k b = band h.D (genericRank X) b i := by
  let A := h.A i
  have step a : R.rk (R.trunc a (h.A i).obj).obj =
      genericRank X (dawn h.L (a-(i+s.k))) := by
    rw [(A.trunc a).rk]
    unfold A
    rw [A_form, dawn_shift h.lens.unit]
    rfl
  rw [delta,step,step,band,D,Caged.flag_apply,Caged.flag_apply,Int.cast_sub,
    sub_add_cancel_right,
    show s.k+b-(i+s.k) = -(↑i-b) by ring]

theorem contain {b : ℝ} (c : Toll v h.L h.M (aid X) b) (i) :
    R.trunc (s.k+b) (h.A i).obj ≤ h.y i := by
  rw [(h.profile i).1.le, Shell.fiber_trunc, A_form,dawn_shift h.lens.unit]
  have u := Mor.sends_iff_push.mp
    (c.dawn_sends h.lens.unit (s.k+b-(i+s.k)))
  rw [Mor.aid_push, show s.k+b-(i+s.k)-b = -(i:ℝ) by ring] at u
  exact u

theorem windows {b : ℤ} (hb : 0 ≤ b)
    (c : Toll v h.L h.M (aid X) b) (i) :
    Window (fun w => s.k * genericRank X ((ord g.sub).run w (h.F i)))
      (fun w => weight t T ((ord (shift t e)).run w (h.G i)))
      ((s.k + b) * band h.D (genericRank X) b i)
      (b * band h.D (genericRank X) b i) := by
  obtain ⟨d,ed⟩ := (h.astable i).lift
  rw [← h.gap, ← (h.profile i).1.fiber]
  have paid := h.lens.paid (h.jkin i) (h.jstable i) b
  exact Paid.window (h.A i).bundle paid d r.pos (by exact_mod_cast hb)
    (g := g) (h.lens.turn (h.akin i) (h.akin i) _ ed)
    ed (h.contain c i) (h.profile i).2

variable {ι : Type}

/-- Remaining program conditions, short gates at price c. -/
structure Lit (x : ι → Mor T T) (m p : ℕ) (c : ℤ) : Prop where
  pos : 0 < R.rank X
  eq : s.k = boom p
  diff : Toll v h.L h.M (aid X) (lag p)
  surge : Surges m p g.sub (genericRank X) h.F
  power : ∀ j ≤ spanN m p + p, Charge h.F (g.hom ^ (2^j : ℕ)) c
  words : ∀ n ≤ p, ∀ w : Fin n → ι, h.Swells (word x w) c

variable {h} {x : ι → Mor T T} {m p : ℕ} {c a : ℤ}

theorem Lit.sparks (k : h.Lit x m p c) (hc : 0 ≤ c) (u : c+c ≤ a*p) :
    Sparks m p r e h.G x a where
  expands := h.lens.expand
  high := h.high
  power j l i := (h.spin hc (k.power j l) i).trans (h.G.mono (by omega))
  words n hn w i := by
    have cost := k.power 0 (Nat.zero_le _)
    rw [pow_zero,pow_one] at cost
    exact Mor.sends_iff_push.mpr
      (((Mor.sends_iff_push.mp (h.slow (k.words n hn w) i)).trans
        (h.climb hc cost (i+c))).trans (h.G.mono (by omega)))

theorem Lit.trial [Finite ι] (k : h.Lit x m p c) (hc : 0 ≤ c) (u : c+c ≤ a*p)
    (pace : Pace a p)
    {T₀ : R.C} {x₀ : ι → Mor T₀ T₀} (amp : Amplifies x₀ x) :
    Trial t x₀ a m p := by
  have top : genericRank X ⊤ = R.rank X := (len R.G).sb_top _
  exact ⟨_,_,amp,_,r,e,
    (k.sparks hc u).burst pace k.eq k.surge (by rw [top]; exact k.pos)
      ((len R.G).sb_bot _) (sizeFn_shift _ _) (by rw [top]; exact h.lens.total)
      h.D (h.windows ((by norm_num : (0:ℤ) ≤ 1).trans (lag_one p)) k.diff)⟩

end Relay
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
