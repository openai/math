module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Safe
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Delivery
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Agreement
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Slide

/-! # Authorization: raising physical evaluations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Vigil

open CategoryTheory.Langlands

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable (v : Vigil x U y)

abbrev Notes (A : Badges) := Epic.Plate v.gear (fun j => (v.a.b j).v A)

def Tiny (i : I) (A : Badges) (M N : v.Notes A) : Prop :=
  (v.reg i A).money.pays (fun j => gap (M j) (N j)) 0

def Agrees (i : I) (A : Badges) (M N : v.Notes A) : Prop :=
  v.Tiny i A M N ∧ v.Tiny i A N M

variable {v} {i : I} {h : ℝ} {A : Badges} {r : v.Fee} {B : v.Strip A}

lemma Tiny.trans {M N Q : v.Notes A} (f : v.Tiny i A M N) (g : v.Tiny i A N Q) :
    v.Tiny i A M Q :=
  Budget.tinyTriangle f g (.of_forall fun _ => ⟨gap_nonneg .., gap_triangle ..⟩)

namespace Safe
variable (s : v.Safe i A h)
include s

lemma high (b : v.Bounded h r) (e : v.Page (v.year i) A h r B) :
    v.Agrees i A (v.tag i A r) (v.issue A B) := by
  obtain ⟨lo,hi⟩ := ((s.settles_and_page b).1.at_page e.genuine)
  obtain ⟨_,f⟩ := s.fiscal
  refine ⟨f.limit (Tendsto.congr' ?_ hi), f.limit (Tendsto.congr' ?_ lo)⟩ <;>
    filter_upwards [s.backed] with j bk <;>
    rw [← bk.high s.ok e.inside] <;> rfl


end Safe
variable {t : ℝ}

lemma Bounded.add (b : v.Bounded h r) (n : 0 ≤ t) :
    v.Bounded (h+t) (Pillar.addC r t) :=
  ⟨add_nonneg b.1 n, fun x => add_nonneg (b.2.1 x) n,
    fun x => add_le_add_left (b.2.2 x) _⟩

namespace Safe
variable (s : v.Safe i A h) (s' : v.Safe i A (h+t))
include s

include s' in
lemma tighter (b : v.Bounded h r) (e : v.Page (v.year i) A h r B) (n : 0 ≤ t) :
    v.Agrees i A (v.tag i A (Pillar.addC r t)) (v.issue A (v.raise t A B)) := by
  let N := (v.reg i A).push t (v.tag i A r)
  let H : v.Notes A := v.tag i A r
  have w (j) : N j = (tau t _).push (H j) := by
    change (tau (1 * t) _).push _ = _; rw [one_mul]
  have mid : v.Agrees i A (v.tag i A (Pillar.addC r t)) N := by
    obtain ⟨_,f⟩ := s.fiscal
    have high := s.full b
    have low := s'.full (b.add n)
    exact ⟨f.low b.2.1 (s'.room (b.add n))
        (s'.deep n ((le_add_of_nonneg_left b.1).trans (le_add_of_nonneg_right s'.pos.le))) high low.pays,
      f.kill b.2.1 n le_rfl high.pays low⟩
  obtain ⟨lo,hi⟩ := s.high b e
  refine ⟨mid.1.trans (Budget.tinyLe lo ?_), Tiny.trans (Budget.tinyLe hi ?_) mid.2⟩ <;>
    filter_upwards [s.backed] with j bk <;>
    rw [w, bk.issue_raise s.ok] <;>
    exact ⟨gap_nonneg .., Mor.gap_push ..⟩

lemma physical {B₁ B₂ : v.Strip A} (in₂ : B₂ ≤ native v.k A)
    (f : v.Tiny i A (v.issue A B₁) (v.issue A B₂)) :
    (rate (v.year i) v.a.T v.fuel.gears (fun j => A.withZoom (v.a.z j))).Below B₂ B₁ := by
  intro ε ep
  filter_upwards [s.backed, Tendsto.eventually f (gt_mem_nhds ep)] with j bk n
  let r := v.dA A j
  let σ := (v.k j).stamp A
  have u := le_of_lt ((div_lt_iff₀ ((v.reg i A).crate.cash_pos j)).mp n)
  apply (mul_le_mul_iff_right₀ σ.pos).mp
  change gap (v.issue A B₁ j) (v.issue A B₂ j) ≤ ε * (1 * (σ.factor * r)) at u
  rw [one_mul, mul_left_comm] at u
  rw [← σ.gap_sp]
  change gap (dual v.k A B₁ j) (dual v.k A B₂ j) ≤ _
  rw [← bk.high s.ok in₂]
  exact ((v.ship j A).gap_gc _ _).ge.trans u

include s' in
lemma raise (b : v.Bounded h r) (n : 0 ≤ t) (e : v.Page (v.year i) A h r B) :
    v.Page (v.year i) A (h+t) (Pillar.addC r t) (v.raise t A B) := by
  obtain ⟨_,page⟩ := (s'.settles_and_page (b.add n)).2
  have a := s'.high (b.add n) page
  have f := s.tighter s' b e n
  refine ⟨page.genuine.congr
      (s.physical page.inside (f.2.trans a.1))
      (s.physical (fun _ => inf_le_left) (a.2.trans f.1)),
    fun _ => inf_le_left, fun j => inf_le_of_right_le ?_⟩
  rw [← tau_ker, add_comm, tau_add n b.1, Mor.ker_seq, tau_ker]
  exact Mor.pull_mono _ (e.ceiling j)

end Safe

/-- Physical raising in each year: works for any bounded nonnegative rate
and every badge's page. (Fixed bounds and raising distance.) -/
theorem Painted.raises [LocalCore C] [SemTensor C] [TailTensor C]
    (paint : v.Painted) (h : ℝ) (n : 0 ≤ t) :
    ∀ᶠ i in U.f, ∀ A, v.ok i A → ∀ {r}, v.Bounded h r →
      ∀ {B}, v.Page (v.year i) A h r B →
      v.Page (v.year i) A (h+t) (Pillar.addC r t) (v.raise t A B) := by
  filter_upwards [paint.safe h, paint.safe (h+t)] with i s u A ok r b B
  exact (s A ok).raise (u A ok) b n

/-- Physical raising keeps ready supply, thus also for the low pages. -/
theorem Painted.raise [LocalCore C] [SemTensor C] [TailTensor C]
    (paint : v.Painted) (b : v.Bounded h r) (n : 0 ≤ t)
    {d : v.Copy} (ready : v.Ready h r d) :
    v.Ready (h+t) (Pillar.addC r t)
      (fun V A => v.raise t A (d V A)) := by
  filter_upwards [paint.raises h n, ready] with i u d A ok
  exact u A ok b (d A ok)

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
