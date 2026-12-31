module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Statement

/-!
# Recovery from both unary inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter _root_.Topology
open scoped Ac

lemma partition_region {X Y A : Badges} {x y : ℕ} (p : Partition x y X Y A)
    (z : ℕ) (h : z ∈ X.slots) : X.atSlot z = A.atSlot z := by
  rw [p.left, Finset.mem_singleton] at h
  rw [h, ← p.at_left]
  ext b
  simp

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {E : Type*}
open PressureRoots
variable {μ : E → f.Single}
  {a : S.QuakeShape} {b : Banner l a}
  {C : Set S.clock.Color} {r : ℝ} {D : Daylight S}
  {n : Bower l a} {m : Mode n} {Ω : Plaque S}
  {e : Episode I l a}
  [Serre.Available.{0}]

structure Ready (e : Episode I l a) (b : Banner l a) (μ : E → f.Single)
    (A : Badges) (k : ℕ) : Prop where
  ink : Album.CanPrint e.r A μ k e.U (Bank.double.tier e.r A)
    (e.r.s0.wage e.r.x ⊤ A) b.root b.w b.j
  valid : ∀ v, ((pages e.r A μ).cap v).Valid e.U

def Spark (μ : E → f.Single) (l : S.Scope p) (D : Daylight S) : Prop :=
  ∀ ⦃a⦄ ⦃b : Banner l a⦄ ⦃C r⦄, b.Law C r →
  ∀ {I} (e : Episode I l a), e.Valid b C →
  ∀ A ⊆ e.A, ∀ k, A.slots = {k} → Single e.r A → e.r.Valid e.U A →
    b.j ≤ D.apertureX b.root C r e.r.x A →
    Ready e b μ A k

private def round (f : Fleet R p) (v : I → f.Single) : f.Round I where
  C i := (v i).C
  D i := (v i).D
  has i := (v i).has

omit [GenericKit] [Serre.Available] in
private theorem rhs_eq (t j c η P : ℝ) :
    rhs b e Ω t j c η P = (c*t)⁻¹ * P + rhs b e Ω t j c η 0 := by
  unfold rhs
  ring

variable {L : Duet b e.r e.X e.Y μ} {t j c η η' w : ℝ}
variable [Nonempty E]

omit [Serre.Available] in
private theorem average
    (part : Partition b.x b.z e.X e.Y e.A)
    (lace : Laced e.r μ)
    {tx tz}
    (hx : (pages e.r e.X μ).Size e.U L.left.book tx)
    (hy : (pages e.r e.Y μ).Size e.U L.right.book tz)
    (pos : 0 < c*t) (hw : c*t < w) (room : e.sigma * η' < η)
    {ι : Type} [Fintype ι] (list : ι → b.Plaint e.r.v)
    (earned : ∀ v : I → E, e.Recovers (stage S (μ ∘ v)) b Ω j c t η' w
      (fun i => (L.printer v).sale part (list i))) :
    Guarantee e.U (fees b e e.r μ Ω t j)
      (L.bill list e.A) w (rhs b e Ω t j c η) := by
  have : Nonempty ((home e e.r μ).arrays e.U (ticket b e e.r Ω t)) :=
    ⟨⟨_, rolls.empty⟩⟩
  have eq : rhs b e Ω t j c η = _ := funext (rhs_eq t j c η)
  rw [eq]
  obtain ⟨d, bd⟩ := L.bill_bound list part hx hy
  have wpos := pos.trans hw
  refine guarantee (d := d) (d₁ := rhs b e Ω t j c (e.sigma * η') 0)
    wpos (inv_pos.mpr pos) ?_ ?_ ?_ ?_
  · exact sub_lt_sub_left room _
  · exact bd.mono fun _ h _ gt => h _ (wpos.trans gt)
  · intro u i x
    exact div_nonneg (rk_nonneg _) ((home e e.r μ).unit_pos i).le
  · intro u v
    obtain ⟨n,B,valid⟩ := u.2
    filter_upwards [valid, earned v n B 1 one_pos] with i a help W gt
    have fct := sub_nonneg.mpr (div_le_one_of_le₀ gt.le (wpos.trans gt).le)
    rw [← rhs_eq, L.bill_eq list part lace v]
    have dv (x y z : ℝ) : x / (y*z) = x / y / z := by ring
    rw [dv _ _ W]
    apply (mul_le_mul_of_nonneg_left (le_max_left _ 0) fct).trans
    exact (help (u.1 i) ⟨a.2,fun x hx => (a.1 x hx).1,fun x hx => (a.1 x hx).2⟩).2 W gt

variable [HaveLocale] [VelocityKit.{0}]

theorem law (ink : Spark μ l D)
    (sings : ∀ e, ∃ q : Vocalist R p (μ e).C, q.vox = (μ e).D)
    (recov : Recovery f l D) : Law μ l D := by
  intro a b C r Law n supports m Ω G hG M Q j c t η hc cj jb ht hη
  let Q' := max Q 0 + 1
  have pos : 0 < Q' := by unfold Q'; positivity
  obtain ⟨w,hw,k,sg,wins⟩ := recov Law supports m Ω G hG M hc cj jb ht (div_pos hη pos)
  refine ⟨w, hw, k, sg, stable k supports.root, ?_⟩
  intro I e h mild thru total density timed
  have room : e.sigma * (η / Q') < η := by
    rw [← mul_div_assoc, div_lt_iff₀ pos, mul_comm]
    exact mul_lt_mul_of_pos_left
      (density.trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))) hη
  have := h.ci
  have both := ink Law e h
  have forX := both e.X h.partition.cat.left _ h.partition.left mild.1
    (h.valid.region h.partition.cat.left (partition_region h.partition)) thru.left
  have forY := both e.Y h.partition.cat.right _ h.partition.right mild.2
    (h.valid.region h.partition.cat.right (partition_region h.partition.symm)) thru.right
  obtain ⟨lt,lk,lp⟩ := forX.ink.issue
  obtain ⟨rt,rk,rp⟩ := forY.ink.issue
  let L : Duet b e.r e.X e.Y μ := ⟨lt, rt⟩
  have lace := laced_of_vocalists e.r μ sings
  have pk := L.packed h.partition lace lk.packed rk.packed forX.valid forY.valid
  refine ⟨L, {
    left := lk
    right := rk
    product_packed := pk
    laced := lace
    product_covers := ?_
    actual := k.play_actual supports.root timed
    recovery := ?_
  }⟩
  · exact Notebook.Packed.covers fun n ε pos =>
      (pk n ε pos).mono fun _ ok ei z hz => ok ei z hz.1.1
  · intro ι _ s play
    refine average (e := e) (L := L) h.partition lace lk.ordinary.size rk.ordinary.size (mul_pos hc ht)
      hw room _ ?_
    intro v
    have : ∀ i, Subsingleton (Eval ((round f (μ ∘ v)).C i)) :=
      fun i => (μ (v i)).solo
    exact wins e h thru total timed play (round f (μ ∘ v)) (L.printer v)
      ⟨h.same, fun a ha eq => lp a ha eq v, fun a ha eq => rp a ha eq v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
