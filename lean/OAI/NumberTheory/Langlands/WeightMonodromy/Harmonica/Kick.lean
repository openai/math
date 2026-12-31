module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Concert
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Slate

/-!
# Passive kick tolls
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands SetTheory.Langlands

open Real _root_.Filter

namespace Kick

variable {Y I M X : Type} [AddCommGroup Y] [AddCommGroup M] [AddCommGroup X]
variable (F : X → I → M) (θ : Y →+ X)

private def slide (w : Deck Y I M × X) : Deck Y I M × X :=
  let z := w.2 + θ w.1.1
  ((w.1.1, w.1.2.1, w.1.2.2 - (F z - F w.2)), z)

private lemma plus (φ : Y →+ X) (w) :
    slide F θ (slide F φ w) = slide F (θ + φ) w := by
  simp only [slide, AddMonoidHom.add_apply]
  rw [add_comm (θ _), ← add_assoc]
  congr 3
  abel

private lemma zero (w : Deck Y I M × X) : slide F 0 w = w := by simp [slide]

public def act : Equiv.Perm (Deck Y I M × X) where
  toFun := slide F θ
  invFun := slide F (-θ)
  left_inv w := by rw [plus, neg_add_cancel, zero]
  right_inv w := by rw [plus, add_neg_cancel, zero]

public lemma action (φ : Y →+ X) (w) :
    act F θ (act F φ w) = act F (θ + φ) w := plus ..

variable [Finite Y] [Finite I] [Finite M] [Finite X]

/-- Low vertex reveals `y-d(m)` and `z-h(m)`. Under the action,
reading z' is like reading `z-h(m)` provided F(θ d(m)) ≈ h(m). -/
public lemma beat (d : M → Y) (h : M → I → M)
    {D E : ℕ} (a : FewAdd D F) (b : Few E (fun z => F (θ (d z)) - h z)) :
    ((veil d h).prod ⊥).toll (((veil d 0).prod ⊥).comap (act F θ)) ≤
      2 * log (↑(D*D*E : ℕ) : ℝ) := by
  have loss : Few (D*D*E)
      (fun w : Deck Y I M × X =>
        (F (w.2 + θ w.1.1) - F w.2) - h w.1.2.1 - F (θ (w.1.1 - d w.1.2.1))) := by
    refine (((a.errors Prod.snd (fun w => θ w.1.1)).sub
      (a.sub_errors (fun w => θ w.1.1) (fun w => θ (d w.1.2.1)))).add
      (b.comp fun w => w.1.2.1)).congr fun w => ?_
    rw [map_sub]
    abel
  refine toll _ _ loss fun w v e => ?_
  simp [veil_same,key,act,slide]
  intro g
  rw [g, sub_left_inj] at e
  constructor <;> intro r
  · linear_combination (norm := abel) r - e
  · linear_combination (norm := abel) r + e

public lemma static {D} (a : FewAdd D F) :
    ((⊤ : Reading (Deck Y I M)).prod ⊥).toll
      (((⊤ : Reading (Deck Y I M)).prod ⊥).comap (act F θ)) ≤ 2 * log D := by
  refine toll _ _ (a.errors Prod.snd fun w => θ w.1.1) fun w v e => ?_
  simp [act,slide,Prod.ext_iff]
  intro g _
  rw [g, sub_left_inj] at e
  rw [g,e]
  simp

end Kick


open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField Word RankMotion

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows (AbsGal ℚ) K) (S : Slate E)
variable {m N n : ℕ}
local notation "G" => AbsGal ℚ
local notation "I" => Fin (m ^ 2)

@[expose] public section

abbrev Rod (m n : ℕ) := Fin (m^2) → R.ι → Word K n

variable (K) in
abbrev Spare (m n : ℕ) := Fin (m^2) → Word K n

abbrev Stop (m n N : ℕ) := Deck (Tape R n) (Fin (m^2)) (Digit N) × Spare K m n

def strike (θ : Rod R m n) : Tape R n →+ Spare K m n where
  toFun y i := θ i ⬝ᵥ y ()
  map_zero' := by ext; simp
  map_add' := by intros; funext; simp [dotProduct_add]

def stamped (g : G) : Rod R m n →+ Spare K m n where
  toFun θ i := θ i ⬝ᵥ redVec n (R.col g)
  map_zero' := by ext; simp
  map_add' := by intros; funext; simp [add_dotProduct]

def hide (n N : ℕ) (g : G) (x : Digit N) : Tape R n :=
  fun _ => c.red n (S.puck x) • redVec n (R.col g)

lemma strike_hide (θ : Rod R m n) (g : G) (x : Digit N) (i : I) :
    strike R θ (hide c R S n N g x) i =
      stamped R g θ i * c.red n (S.puck x) := by
  exact (dotProduct_smul ..).trans (mul_comm ..)

def ink (u : ℂ) (N : ℕ) (x : Spare K m n) (i : I) : Digit N :=
  S.play c u N (x i)

def bill (m : ℕ) : ℝ :=
  let D := Slate.debt c ^ (m^2)
  let H := Slate.dues c ^ (m^2)
  200 * (1 + max 0 (max (2*log D) (2*log (↑(D*D*H:ℕ) : ℝ))))

def press (u : ℂ) (N : ℕ) (θ : Rod R m n) : Equiv.Perm (Stop R m n N) :=
  Kick.act (ink c S u N) (strike R θ)

lemma compose (u : ℂ) (θ φ : Rod R m n) (w) :
    press c R S u N θ (press c R S u N φ w) = press c R S u N (θ + φ) w := by
  have e : strike R (θ+φ) = strike R θ + strike R φ := by
    ext y i
    exact add_dotProduct ..
  unfold press
  rw [e, Kick.action]

lemma bill_nonneg : 0 ≤ bill c m := by unfold bill; dsimp; positivity

variable (u : ℂ)

private lemma few_pi {X Z : Type} {f : X → I → Z} {D}
    (h : ∀ i, Few D fun x => f x i) :
    Few (D ^ (m^2)) f := by
  simpa using Few.pi h

lemma formats :
    FewAdd (Slate.debt c ^ (m^2)) (ink c S u N (m:=m) (n:=n)) := by
  unfold FewAdd
  apply few_pi
  intro i
  exact (S.adds c u (n:=n) (N:=N)).errors
    (fun p : Spare K m n × Spare K m n => p.1 i) (fun p => p.2 i)

variable [NeZero N] {r : ℝ}

lemma baseTurn (θ : Rod R m n) (hr : 0 ≤ r) :
    Turns (R:=R) (m:=m) r (bill c m * r) (press c R S u N θ) ⊤ ⊤ := by
  unfold Turns bill press
  dsimp only
  rw [mul_right_comm 200 r]
  refine mul_le_mul_of_nonneg_right ?_ hr
  gcongr
  exact (Kick.static _ _ (formats ..)).trans ((le_max_left ..).trans (le_max_right ..))

lemma turn (θ : Rod R m n) (g : G) {h : Digit N → I → Digit N}
    {ν : I → ℂ} (music : ∀ i, Slate.Song (ν i) fun x => h x i) (hr : 0 ≤ r)
    (reach : ∀ i, ∃ z : 𝓞 E, stamped R g θ i = c.red n z ∧
      house (z:E) * N ≤ c.base ^ n ∧ ‖S.ear u z - ν i‖ * N ≤ 1) :
    Turns (R:=R) (m:=m) r (bill c m * r) (press c R S u N θ)
      (veil (hide c R S n N g) 0) (veil (hide c R S n N g) h) := by
  have low : Few (Slate.dues c ^ (m^2))
      (fun x => ink c S u N (strike R θ (hide c R S n N g x)) - h x) := by
    apply few_pi
    intro i
    obtain ⟨z,e,t,t'⟩ := reach i
    simp only [Pi.sub_apply, ink, strike_hide, e]
    exact S.track c u (music i) z t t'
  unfold Turns bill press
  dsimp only
  rw [mul_right_comm 200 r]
  refine mul_le_mul_of_nonneg_right ?_ hr
  gcongr
  exact (Kick.beat _ _ _ _ (formats ..) low).trans
    ((le_max_right ..).trans (le_max_right ..))

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
