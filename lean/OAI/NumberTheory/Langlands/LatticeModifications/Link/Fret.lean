module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean.Scout
public import OAI.NumberTheory.Langlands.LatticeModifications.Idioms
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Trill

public import Mathlib.Order.Filter.Finite

/-!
# String frets

Suppose a calibrated stratum price is read by a single function on
an inspection chart. It vanishes on later strata; earlier prices
shield it in the tropical comparison. Thus on arbitrary points of
the chart it can replace the forest price for calculations near
the minimum, without having to equal it far off the stratum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}
  {V I : Type*} [LinearOrder I]

/-- A coordinate reads a notch. -/
structure Fret (l : Lace X.special.gd V I) (q : Inspection X.space)
    (c : q.ι) (r : ℝ) (v : V) (i : I) : Prop where
  pos : 0 < r
  reads (A : ValEnv R.k) (a : q.space A.R) (j)
      (p : (X.special.space.red (l.band j)).space A.R) :
    let s := (X.special.space.red (l.band j)).ι.app p
    X.spIncl.app s = q.over.app a → point s ⊥ ∈ l.stratum j →
    (i < j → q.coord c a = 0) ∧
    (i = j → q.coord c a ≠ 0 ∧
      r * A.val (A.ι (q.coord c a)) = (l.stamp v j).price A p)

namespace Fret

variable {w : Bean X.param.Touch V I} {l : Lace X.special.gd V I} {q : Inspection X.space}
  {c : q.ι} {r : ℝ} {v : V} {i : I}

def Catches (w : Bean X.param.Touch V I) (q : Inspection X.space)
    (c : q.ι) (r : ℝ) (v : V) (i : I) (P : ℝ) : Prop :=
  ∀ {z : X.param.Touch}, IsAlgClosed z.A.K →
    ∀ {a : q.space z.A.R}, q.over.app a = z.x →
      ∀ {d : ℝ}, 0 < d → P*d ≤ 1 →
        (∀ j, j < i → P*d ≤ w.x z v j) →
          min d (w.x z v i) = trill z.A r d (q.coord c a)

lemma catches (f : Fret l q c r v i) (ins : w.Inspects l) :
    ∃ M, ∀ P, M ≤ P → Catches w q c r v i P := by
  obtain ⟨H,hH,s⟩ := ins.scouts q
  let k := max 1 r⁻¹
  have k₀ : 1 ≤ k := le_max_left ..
  refine ⟨H*k + 1,?_⟩
  intro P hm z alg a ha d dp shallow shield
  have hd := mul_lt_mul_of_pos_right (show H*k < P by linarith only [hm]) dp
  rw [mul_assoc] at hd
  have dk : d ≤ k*d := le_mul_of_one_le_left dp.le k₀
  obtain ⟨j,e,je,ear,low,b,near,p,qb,ps,price⟩ :=
    s z alg a ha _ (dp.trans_le dk) (hd.le.trans shallow)
  have ij := le_of_not_gt fun lt => hd.not_ge ((shield j lt).trans (low v))
  obtain ⟨late,same⟩ := f.reads _ b j p qb ps
  have through : d ≤ r*e :=
    (div_le_iff₀' f.pos).mp (((div_eq_inv_mul ..).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right ..) dp.le)).trans je)
  rw [trill.eq_of_deep z.A f.pos.le ((near.1 c).imp id (fun h =>
    through.trans (mul_le_mul_of_nonneg_left h f.pos.le)))]
  rcases ij.eq_or_lt with rfl|lt
  · obtain ⟨n,h⟩ := same rfl
    rw [trill.ne _ n,h,price]
  · rw [late lt,trill.zero,min_eq_left (dk.trans (ear v i lt))]

end Fret

namespace Fret

open Filter

lemma all [Finite V] [Finite I] {w : Bean X.param.Touch V I}
    {l : Lace X.special.gd V I} (ins : w.Inspects l) {q : Inspection X.space}
    {c : V → I → q.ι} {r : V → I → ℝ}
    (h : ∀ v i, Fret l q (c v i) (r v i) v i) :
    ∀ᶠ P in atTop, ∀ v i, Catches w q (c v i) (r v i) v i P := by
  simp only [eventually_all]
  exact fun v i => eventually_atTop.mpr ((h v i).catches ins)

variable {A J C : Type*} [Fintype A] {D : Dialect J C A I}

lemma mirror {w : Bean X.param.Touch (Option A) I} (law : w.Law)
    {q : Inspection X.space}
    {c : Option A → I → q.ι} {r : Option A → I → ℝ}
    {P u} (t : w.Trial D.T D.ε P u)
    (h : ∀ v i, Catches w q (c v i) (r v i) v i P)
    {z : X.param.Touch} (alg : IsAlgClosed z.A.K)
    {a : q.space z.A.R} (ha : q.over.app a = z.x)
    {y : Option A → I → ℝ} (nonneg : ∀ v i, 0 ≤ y v i)
    (hy : ∀ v i, min (D.T v i*u) (y v i*u) =
      trill z.A (r v i) (D.T v i*u) (q.coord (c v i) a)) :
    Speech.Mirrors D (fun v i => w.x z v i / u) y := by
  apply Speech.mirrors t.hier
  · intro v i
    exact le_min (div_nonneg (law.values ..) t.money.le) (nonneg ..)
  · obtain ⟨i,h⟩ := law.unit z
    exact fun v => ⟨i, by rw [h,zero_div]⟩
  intro v i hi
  have k := t.hier.K_one
  have p := (zero_lt_one.trans_le k).trans t.prec
  have d := mul_pos (t.hier.pos v i) t.money
  have e : min (D.T v i*u) (w.x z v i) = min (D.T v i*u) (y v i*u) := by
    rw [hy]
    apply h v i alg ha d
    · apply le_trans _ (t.shallow v i)
      rw [mul_assoc P]
      exact le_mul_of_one_le_left (mul_pos p d).le k
    intro j hj
    rw [← mul_assoc]
    refine (le_div_iff₀ t.money).mp (le_trans ?_ (hi j hj))
    rw [le_div_iff₀' (by norm_num : (0:ℝ)<2)]
    have r := t.cross v v j i hj
    refine (le_mul_of_one_le_left (mul_pos (by norm_num)
      (mul_pos p (t.hier.pos ..))).le k).trans ?_
    simpa only [← mul_assoc,mul_comm w.K 2] using r
  rw [div_eq_iff t.money.ne', le_min_iff, le_div_iff₀ t.money,
    ← show (D.T v i * u ≤ y v i * u ↔ D.T v i ≤ y v i) by rw [mul_le_mul_iff_left₀ t.money]]
  generalize D.T v i * u = d, w.x z v i = a₁, y v i*u = a₂ at e ⊢
  clear * - e; grind

end Fret
end OAI.NumberTheory.Langlands.LatticeModifications.Link
