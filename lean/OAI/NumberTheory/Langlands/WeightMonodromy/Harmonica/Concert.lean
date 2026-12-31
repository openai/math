module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Rail
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Crossing
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Radio
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Chart
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Panel.EvalTools
import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.Panel.PanelRelabel

/-!
# No-go theorem at a fixed set of budgets
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT Panel Word RankMotion

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (c : Codec E K) (R : Rows G K) {b n : ℕ}

variable {L₀ L : GField} {le : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {M Ξ : Type} [Finite M] [AddCommGroup M] [Finite Ξ] [Nonempty Ξ]
variable {m : ℕ}
local notation "I" => Fin (m^2)
local notation "Ω" => Deck (Tape R n) I M

variable {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]
variable {X : C} {μ T q l B r a A W δ w : ℝ} {k : ℕ}
variable (P : Chart le bad (m^2) μ T q l X)
variable {d : L.G → M → Tape R n}
variable {Γ : Type} [Add Γ]

@[expose] public section

/-- Finite numerical conditions. `B` initial cost envelope, `m` large afterward.
`k` frame loss index; `a` incidence tolerance parameter; `A` amplitude envelope;
`W` clipping; `δ` radio accuracy; `w` traffic fee; `r` rate. -/
structure Budget (B : ℝ) (b m k : ℕ) (r T q l a A W δ w : ℝ) : Prop where
  big : 1000 * B^2 < m
  one : 1 ≤ B
  hole : √(r * width R b + 1) + 1 ≤ B
  cassette : Cassette m A (a^2)
  audible : Audible R A (a^2) a r k
  fee : Calibrated.fee (Fintype.card R.ι) A (a^2) (cost c r) ≤ 1/2
  low : farError T q l ≤ (a^2)^4
  high : exp (-q) ≤ (a^2)^4
  vol : 1 ≤ A
  pos : 0 < a
  small : a ≤ 1
  defect : 18 * farError T q l ≤ δ
  acc : PairAccuracy W m (1/16) δ
  crackle : m * Radio.crackle A (a^2) W w ≤ 1/8
  clip : 0 < W
  traffic : 0 ≤ w



structure View (le : L₀ ≤ L) (bad : Set (FinPlace ℚ)) (q : ℝ)
    (d : L.G → M → Tape R n) (b k : ℕ) where
  lift : L.G → G
  paid : ∀ x y p, Frob bad x y p → log p.q ≤ 200*q → Paid c R b (d x) (lift y)
  side : R.ι → L₀.G
  f : R.ι → R.ι → K
  basis : ApproxBasis f k
  close : ∀ j y, GField.res le y = side j →
    dist (R.row (lift y)) (f j) ≤ (((resChar K).val : ℝ) ^ (k+1))⁻¹

variable {c R}

/-- Initial reading at low vertex. -/
def start (d : L.G → M → Tape R n) (i : Idx P.low) : Reading Ω :=
  veil (d ((P.low i.1).label i.2)) 0

/-- Alternately final. -/
def hook (d : L.G → M → Tape R n) (rot : Idx P.low → Equiv.Perm M) (i : Idx P.low)
    (final : Bool) : Reading Ω :=
  veil (d ((P.low i.1).label i.2)) (if final then solo i.1 (rot i) else 0)

/-- Active reading turns to another by a passive+active kick, with bounded traffic cost.
Order `toll` hook, kicked initial. -/
def Turns (r w : ℝ) (τ : Equiv.Perm (Ω × Ξ)) (x y : Reading Ω) :=
  200 * r * (1 + (y.prod ⊥).toll ((x.prod ⊥).comap τ)) ≤ w

structure Walk (Γ Ξ : Type) [Add Γ] (d : L.G → M → Tape R n) (r δ w : ℝ) where
  rot : Idx P.low → Equiv.Perm M
  turns : Γ → Equiv.Perm (Ω × Ξ)
  action (g h : Γ) (x) : turns g (turns h x) = turns (g + h) x
  law : Bool → FinLaw (Idx P.low → Γ)
  close : ∃ t ≤ δ, Close t P.obs (law false) (law true)
  travel (final) (s) : s ∈ (law final).support → ∀ i,
    Turns r w (turns (s i)) (start P d i) (hook P d rot i final)
  anchor (g) : Turns r w (turns g) ⊤ ⊤

end

variable {R c}
variable (O : Panel (Deck (Tape R n) (Fin (m^2)) M × Ξ) C D)
variable (view : View c R le bad q d b k) (walk : Walk P Γ Ξ d O.rate δ w)
variable (bud : Budget c R B b m k O.rate T q l a A W δ w)
variable (bo : Booth O X A (a^2)) (cal : Calibrated O.left X A (a^2))
variable [EvalAPI] [BookAPI]

private def voice (final : Bool) (i : I) :=
  O.left.eval (P.low i).lay (fun j => (hook P d walk.rot ⟨i,j⟩ final).point)

section

omit [Finite Ξ] [Nonempty Ξ]
include bud cal

private lemma finale :
    Slack (ambient O.left X) (dark O.left X) (voice P O walk true) := by
  apply cal.slack
  intro i
  have h := cal.toBooth.fine ((P.defect_low i).trans bud.low)
  exact cal.flushed h _ i _ (cal.toBooth.straight h (fun _ => cheap_point _))

variable (hb : b ≤ n)

private def look (j : R.ι) (y : (P.high (view.side j)).I) :=
  view.lift ((P.high (view.side j)).label y)

private def accent (j : R.ι) :=
  O.left.eval (P.high (view.side j)).lay (fun i =>
    (wrap (glance c R hb (look P view j i))).point)

private lemma cross (i : I) (j : R.ι) :
    -(2*cost c O.rate + 2*hiss A (a^2)) ≤
      pairing (accent P O view hb j) (voice P O walk false i) +
      pairing (accent P O view hb j) (dark O.left X) := by
  let edge := P.pair i (view.side j)
  have lo := cal.toBooth.fine ((P.defect_low i).trans bud.low)
  have gr : ((P.low i).lay.map (P.low i).label).Fine (a^2) :=
    cal.toBooth.fine lo.defect
  have hi := cal.toBooth.fine ((P.defect_high (view.side j)).trans bud.high)
  have lay := cal.toBooth.fine (edge.defect.trans bud.high)
  have s := cal.toBooth.refineShot lay gr (edge.left.mono bud.high)
    (x := fun x => (veil (d x) 0).point) (fun _ => cheap_point _)
  rw [O.left.evalSpec.map] at s
  refine cal.auditionDebt lay (d := fun e => d e.1) s
    (cal.toBooth.refineShot lay hi (edge.right.mono bud.high) (fun y =>
      cheap_point (wrap (glance c R hb (look P view j y)))))
    (sqrt_nonneg _) ?_
  intro e
  exact charge hb cal.toBooth.sparse cal.rate _ (fun pos =>
    let ⟨_, hp, log⟩ := edge.link e pos
    view.paid _ _ _ hp log)

include hb view
private lemma onset [PairStair] :
    Taut (dark O.left X) B (voice P O walk false) := by
  refine Calibrated.taut (accent P O view hb) _ (front c R hb) (cost c O.rate) _ ?_
    (cross P O view walk bud cal hb) bud.fee cal.norm ?_ ?_
  · intro i
    have lo := cal.toBooth.fine ((P.defect_low i).trans bud.low)
    exact cal.start lo (cal.toBooth.straight lo (fun _ => cheap_point _))
  · rw [Reading.energy_point, front_mass, mul_add, cal.rate]
    exact bud.hole
  · exact through c R hb cal.toBooth bud.pos
      (fun j => cal.toBooth.fine ((P.defect_high (view.side j)).trans bud.high))
      (look P view) view.basis (fun j y => view.close _ _ (P.label_high _ y)) bud.audible
end

private def slot (i : I) : (P.low i).I ↪ Idx P.low :=
  ⟨fun j => ⟨i,j⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

include bud bo

private lemma broadcast (mirror : Corner.Mirrors O)
    (lobby : List I) (num : lobby.length = m) :
    spread (ambient O.left X) (voice P O walk false) lobby ≤
      spread (ambient O.left X) (voice P O walk true) lobby + 1 := by
  have nn : 0 ≤ δ := le_trans (by unfold farError; positivity) bud.defect
  let S : Radio O X (Idx P.low) Γ :=
    ⟨P.obs, walk.turns, walk.law false, walk.law true, δ, nn, walk.close⟩
  have low i := bo.fine ((P.defect_low i).trans bud.low)
  have tiny i : 18 * (P.low i).lay.defect (len C) ≤ δ :=
    (mul_le_mul_of_nonneg_left (P.defect_low i) (by norm_num)).trans bud.defect
  have hm : 0 < m := by exact_mod_cast zero_lt_one.trans_le bud.cassette.pos
  let pad (x : Reading Ω) := x.prod (⊥ : Reading Ξ)
  have shot i final : Shot O A (a^2) (P.low i).lay
      (fun j => (pad (hook P d walk.rot ⟨i,j⟩ final)).point)
      (voice P O walk final i) := by
    have t := bo.straight (low i)
      (fun j => cheap_point (pad (hook P d walk.rot ⟨i,j⟩ final)))
    unfold voice
    rw [O.eval_left]
    simpa only [pad,Reading.point_prod,Reading.point_bot] using t

  let kick (x : Reading Ω) g := (pad x).comap (walk.turns g)
  have shift h x g : (kick x g).comap (S.turn h) = kick x (g+h) := by
    ext u v
    change (pad x).part.same (walk.turns g (walk.turns h u)) (walk.turns g (walk.turns h v)) ↔ _
    rw [walk.action, walk.action]
    rfl
  refine S.transfer bo.norm lobby (List.ne_nil_of_length_pos (num.symm ▸ hm))
    (B := W) (e := Radio.crackle A (a^2) W w)
    (by rw [num]; exact bud.acc) (by rw [num]; exact bud.crackle) ?_ ?_
  · intro i
    exact S.echo bo mirror (slot P i) (low i) (P.represents _) (tiny _)
      (fun j => kick (start P d ⟨i,j⟩)) (fun h j => shift h _)
      (shot i false) (shot i true) bud.clip bud.traffic
      (fun s hs j => walk.travel false s hs ⟨i,j⟩)
      (fun s hs j => walk.travel true s hs ⟨i,j⟩)
  · let i : I := ⟨0, by positivity⟩
    have eq : ambient O.left X = O.book X (pad ⊤).point := by
      simp [ambient, pad, Reading.point_prod, Panel.book_left_apply, Book.left_apply]
    rw [eq]
    have z := bo.constant (low i) (cheap_point (pad ⊤))
    exact S.echo bo mirror (slot P i) (low i) (P.represents _) (tiny _)
      (fun _ => kick ⊤) (fun h _ => shift h _) z z bud.clip bud.traffic
      (fun _ _ _ => walk.anchor _) (fun _ _ _ => walk.anchor _)

omit bo
include view walk

public theorem impossible [PairStair] (hb : b ≤ n) (mirror : Corner.Mirrors O)
    (norm : len C X = 1) (sp : O.Sparse)
    (weight : O.rate * log (Nat.card M) = 1)
    (bound : O.rate * log (Nat.card (Ω × Ξ)) ≤ A^2) :
    False := by
  have active : O.left.rate * log (Nat.card Ω) ≤ A^2 := by
    rw [Nat.card_prod, Nat.cast_mul] at bound
    exact le_trans (mul_le_mul_of_nonneg_left
      (log_le_log (by exact_mod_cast Nat.card_pos)
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.card_pos)))
      O.rate_nonneg) bound
  have bo : Booth O X A (a^2) :=
    ⟨norm, bud.vol, bound, pow_pos bud.pos _, pow_le_one₀ bud.pos.le bud.small, sp⟩
  have cal : Calibrated O.left X A (a^2) :=
    ⟨⟨norm, bud.vol, active, bo.small, bo.ok, sp.left⟩, bud.cassette, weight⟩
  exact no_transfer opposite bud.one bud.big _ _ (onset P O view walk bud cal hb)
    (finale P O walk bud cal)
    (broadcast P O walk bud bo mirror)

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
