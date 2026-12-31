module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest.Draw
public import OAI.NumberTheory.Langlands.SessionFrame
import OAI.NumberTheory.Langlands.Panel.Session.SessionEval
import OAI.NumberTheory.Langlands.Ripcord
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0ParallelSet

/-!
# Frame support at the desk

Use the row and column supports in their simplest form: standard frame,
no prefix, one stripe. This completes the panel-session budget argument.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest

open ArithmeticGeometry.Langlands Geometry.Langlands

open Sight _root_.Filter

variable {r : Run} {X : GradeSeq.{0,0} UFrame.omega}
  {M : ∀ i, Signals (r.Page i) (X.sys i)}
  (m : Manifest r M)

open Topology Real

private lemma stripes {Ω Z : Type} (s : Stripe Ω Z) (hb : s.base = ⊥) :
    ∃ T : Ripcord Ω Z, s.full = T.pos := by
  have hx : Equip s.x := Equip.prod_snd.comp s.equip
  obtain ⟨B,e,h⟩ := hx
  refine ⟨⟨B,e⟩,?_⟩
  ext x y
  change s.full.part.same x y ↔ (e x).1 = (e y).1
  rw [Stripe.full_same, hb]
  exact (and_iff_right trivial).trans (by rw [h, h])

variable [Panel.Session.API] [Panel.BookAPI] (w : ℕ → PosReal)

local notation "S" => m.desk w

private lemma endpoints {Z : ℕ → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    (dir : StairSide)
    (s : ∀ i, Stripe (r.Page i) (Unit → r.C.Ax → Z i)) (hb : ∀ i, (s i).base = ⊥)
    {d} (hd : Tendsto (fun i => log (Nat.card (Z i)) / r.divisor i)
      UFrame.omega.f (𝓝 d)) :
    ∃ J, coneAdd ((S).book (fun i => (dir.finish (s i)).point)) J =
        (S).book (fun i => (dir.start (s i)).point) ∧
      pairing J J = d * (r.P.d : ℝ)^2 := by
  choose T he using fun i => stripes (s i) (hb i)
  have hop : ConeOpposite ((S).book (fun i => (T i).pos.point))
      ((S).book (fun i => (T i).neg.negPoint)) :=
    (S).book_opp (m.mild_point w _) (m.mild_neg w _)
      (.of_forall fun i A => (T i).opposite _)
  let F := (S).book (fun i => (T i).pos.point)
  have hf : pairing F F = d * (r.P.d : ℝ)^2 := by
    refine ((S).book_energy (c := d * (r.P.d : ℝ)^2) ?_).trans (by rw [m.mass,one_mul])
    refine (hd.mul_const _).congr fun i => ?_
    rw [Ripcord.energy_pos, Nat.card_fun, show Nat.card Unit = 1 from Nat.card_unique,
       pow_one, Nat.card_fun,
      Nat.cast_pow, log_pow,
      show Nat.card r.C.Ax = _ from Nat.card_eq_fintype_card, cast_card_ax, m.rate_eq]
    ring
  cases dir <;> simp only [StairSide.start, StairSide.finish, he, hb, Reading.point_bot,
    Panel.Session.book_zero]
  · exact ⟨_,hop,hop.pairing_self_eq.symm.trans hf⟩
  · exact ⟨F,by simp [F],hf⟩

variable [Panel.Session.FrameAPI]

private lemma bound (dir : StairSide) (b : Bool)
    {n : ℕ → ℕ} {δ : r.C.Ax → ℕ → Type} [∀ k i, Finite (δ k i)]
    (s : ∀ i, Stripe (r.Page i) (Unit → r.C.Ax → Word (r.P.sheet b).K (n i)))
    (hb : ∀ i, (s i).base = ⊥)
    {d} (hd : Tendsto (fun i => log (Nat.card (Word (r.P.sheet b).K (n i))) / r.divisor i)
      UFrame.omega.f (𝓝 d))
    {L : ∀ k, (S).Layouts (δ k)} (hL : ∀ k, (S).Clean (L k))
    {a : ∀ k i, δ k i → r.C.Ax → (r.P.sheet b).O}
    (ha : ∀ k i j, r.c.Prim b (a k i j) k)
    {x : r.C.Ax → (S).Flag}
    (hx : ∀ k, coneAdd (x k) ((S).book (fun i => (dir.start (s i)).point)) =
        (S).eval (L k) (fun i j => ((s i).along dir (fun l => Word.mk _ (a k i j l))).point))
    (z : (S).Flag) :
    2 * ∑ k, pairing z (x k) ≤ dist z 0 ^ 2 + d * (r.P.d : ℝ)^2 := by
  obtain ⟨J,hJ,hJJ⟩ := m.endpoints w dir s hb hd
  suffices h : FrameSupport x J by
    have nn := sq_nonneg (dist (coneAdd J z) 0)
    rw [← pairing_self, pairing_coneAdd_self, hJJ, pairing_self] at nn
    simp_rw [pairing_comm z]
    linarith [h z]
  refine Panel.Session.FrameAPI.support (S) dir s L
    (fun k i j l => a k i j l) (k := fun _ => 0) (by simp) (m.mild_point w _) hL ?_ ?_ hJ
  · let f : r.C.Ax → r.C.Ax → (r.P.sheet b).K := fun k => Pi.single k 1
    have h1 k : ‖f k‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
      by_cases h : l = k <;> simp [f, h]
    refine .of_forall fun i =>
      ⟨f, ⟨h1,fun k => ⟨f k,by simpa using h1 k, fun l => ?_⟩⟩, fun k j => ?_⟩
    · simp [f, Pi.single_apply, eq_comm]
    · rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
      have hp := Word.mk_eq.mp (show Word.mk 1 (a k i j l) =
        Word.mk 1 (if l = k then 1 else 0) by rw [ha k i j l]; split <;> simp)
      by_cases h : l = k <;> simpa [f, h] using hp
  · have e k i j : Word.redVec (n i) (fun l => (a k i j l : (r.P.sheet b).K)) =
        (fun l => Word.mk _ (a k i j l)) := funext fun _ => Word.red_val _
    simpa only [e] using hx

theorem cashbox [CutRepAPI] : m.Cashbox := by
  constructor
  · intro w θ h j b a ha z
    rw [← one_mul ((r.P.d : ℝ)^2)]
    refine m.bound w .line b (fun i => r.c.maskStripe (r.t i) j b) (fun _ => rfl)
      (r.lim_chip b) (fun k => m.high_clean w (h k)) ha ?_ z
    intro k
    have eq i n := Challenge.maskStripe_line (r.t i) j (ha k i n)
    simp only [StairSide.start, Stripe.along, eq]
    change coneAdd _ ((m.desk w).book (fun i => (⊥ : Reading (r.Page i)).point)) = _
    simp_rw [Reading.point_bot]
    simp only [Panel.Session.book_zero]
    simp
    rfl
  refine m.funds fun z => m.bound _ .col r.c.rank
    (fun i => r.c.hideStripe (r.t i)) (fun _ => rfl)
    (r.c.token_lim.comp r.t_ultra)
    m.low_clean (fun k i j => (m.coin k i j).prim) ?_ z
  intro k
  have hs := m.mild_point m.W₀ (fun i => (r.c.hideStripe (r.t i)).full)
  simp only [StairSide.start]
  rw [draw, ← (m.desk m.W₀).spec.eval_book (m.low_clean k) hs]
  exact (m.desk m.W₀).eval_add (m.low_clean k) (m.calm_debt k) hs.calm
    (m.calm_point _ _) (.of_forall fun i j _ => (m.coin k i j).spend (r.t i) _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest
