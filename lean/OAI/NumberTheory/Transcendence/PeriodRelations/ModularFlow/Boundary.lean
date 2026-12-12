module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Kernel
public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Copy

/-!
# Flux protocol from copied boundary tensor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

/-! ### Representing tensors as histograms -/

variable {Z : Type} [Fintype Z]

/-- Resource representing uniform (counting) measure over hidden state `Z`. -/
def Hist (A : Reso) (f : Z → A.X) : Prop :=
  ∀ g : A.X → ℂ, ∑ x, A.T x * g x = ∑ z, g (f z)

namespace Hist

variable {A B : Reso} {f : Z → A.X} {g : Z → B.X}

lemma mem (h : Hist A f) {x} (hx : A.T x ≠ 0) : x ∈ Set.range f := by
  by_contra hv
  have ne : ∀ z, f z ≠ x := fun z e => hv ⟨z, e⟩
  simpa [ne, hx] using h (fun y => if y = x then 1 else 0)

variable [Nonempty Z]

lemma label {S : Finset Plane} (hs : S.Nonempty) :
    Hist (Cap.label S Z) (fun z : Z => fun _ => z) := by
  let := hs.to_subtype
  intro g
  exact Layout.sum_shared_mul g

/-- Comparison by local distinguishability of hidden states. -/
lemma push (a : Hist A f) (b : Hist B g)
    (h : ∀ s i j, A.L.rel s (f i) (f j) → B.L.rel s (g i) (g j)) :
    Push A.L A.T B.L B.T := by
  let z x s := Classical.epsilon (fun i => A.L.rel s (f i) x)
  choose d hd using fun x => B.L.glue (Classical.ofNonempty) (fun s => g (z x s))
  have e i : d (f i) = g i := by
    apply B.L.separate
    intro s
    refine B.L.trans (hd _ _) (h s _ _ ?_)
    exact Classical.epsilon_spec (p := fun j => A.L.rel s (f j) (f i)) ⟨i, A.L.refl ..⟩
  refine ⟨d, ?_, fun w => ?_⟩
  · intro s x y r
    have ez : z x s = z y s := by
      unfold z
      refine congrArg Classical.epsilon (funext fun i => propext ⟨fun t => A.L.trans t r, fun t => A.L.trans t (A.L.symm r)⟩)
    refine B.L.trans (hd x s) ?_
    rw [ez]
    exact B.L.symm (hd y s)
  · rw [a (fun x => w (d x)), b w]
    simp_rw [e]

lemma ready (a : Hist A f) {S : Finset Plane} (hs : S.Nonempty)
    (h : ∀ s ∈ S, ∀ i j, A.L.rel s (f i) (f j) → i = j) :
    A.Ready (width S * bits Z) (10 * bits (S → Z)) :=
  ready_pre (Reso.Gives.push (a.push (label hs)
    (fun s i j e x ex => h s (ex.symm ▸ x.prop) i j e))) (Cap.ready Z hs)

/-- Source distinguishability spec for every site. -/
def view (S : Finset Plane) {I : Type} {D : I → Type}
    (val : ∀ i, Z → D i) (R : I → Finset Plane) (J : Finset I)
    (s : Plane) (x y : Z) : Prop :=
  (s ∈ S → x = y) ∧ ∀ i ∈ J, s ∈ R i → val i x = val i y

variable {I : Type} (D : I → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
variable {S : Finset Plane}

lemma make (hs : S.Nonempty) (val : ∀ i, Z → D i)
    (R : I → Finset Plane) (hR : ∀ i, S ⊆ R i) (J : Finset I) :
    ∃ (A : Reso) (f : Z → A.X), Hist A f ∧
      FTP A.L A.T
        (width S * bits Z + ∑ i ∈ J, (width (R i) - width S) * bits (D i)) ∧
      ∀ s x y, A.L.rel s (f x) (f y) → view S val R J s x y := by
  induction J using Finset.induction_on with

  | empty =>
    refine ⟨_, _, label hs, flatTest_iff.mpr (fun v hv => ?_), ?_⟩
    · rw [Finset.sum_empty, add_zero, ← hv.overhead S]
      exact Cost.share S Z
    · intro s x y e
      exact ⟨fun h => e ⟨s, h⟩ rfl, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨A, f, h, p, v⟩ := ih
    obtain ⟨t, ht⟩ := hs
    have inj : Function.Injective f :=
      fun x y e => (v t x y (by rw [e])).1 ht
    let d : A.X → D i := val i ∘ Function.invFun f
    have dec x : d (f x) = val i x := congrArg _ (Function.leftInverse_invFun inj x)
    have hr : readable A.L A.T d S := by
      intro s hs x y hx hy e
      obtain ⟨x, rfl⟩ := h.mem hx
      obtain ⟨y, rfl⟩ := h.mem hy
      rw [(v s x y e).1 hs]
    let C : Reso := {
      X := A.X × (R i → D i)
      L := A.L.prod (broadcast (R i) (D i))
      T := extended A.T d (R i) }
    refine ⟨C, fun x => (f x, fun _ => d (f x)), ?_, ?_, ?_⟩
    · intro (g' : A.X × (R i → D i) → ℂ)
      change ∑ z, extended A.T d (R i) z * g' z = _
      rw [Fintype.sum_prod_type]
      simp only [extended, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact h (fun x => g' (x, fun _ => d x))

    · rw [Finset.sum_insert hi, add_comm (_ * bits (D i)), ← add_assoc]
      refine flatTest_iff.mpr fun e he => ?_
      have cp := TensorCost.Mask.copy he.good (flatTest_iff.mp p e he) ⟨t, ht⟩ hr
        (Set.ncard_le_card _) (R i)
      rw [Finset.union_eq_right.mpr (hR _), he.overhead, he.overhead] at cp
      exact cp
    · intro s x y e
      obtain ⟨a, b⟩ := v s x y e.1
      refine ⟨a, fun k hk hs => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hk
      · rw [← dec, ← dec]
        exact e.2 ⟨s, hs⟩ rfl
      exact b k hk hs

lemma supplied [Fintype I] (a : Hist A f) (hs : S.Nonempty)
    (val : ∀ i, Z → D i) (R : I → Finset Plane) (hR : ∀ i, S ⊆ R i)
    (h : ∀ s x y, view S val R Finset.univ s x y → A.L.rel s (f x) (f y)) :
    FTP A.L A.T (width S * bits Z + ∑ i, (width (R i) - width S) * bits (D i)) := by
  obtain ⟨B, g, b, p, v⟩ := make D hs val R hR Finset.univ
  exact flatTest_iff.mpr fun e he => (flatTest_iff.mp p e he).res
    (b.push a (fun _ _ _ r => h _ _ _ (v _ _ _ r))).res

end Hist

/-! ### Boundary tensors and placements -/

namespace Tile
open scoped Real
variable (T : Tile) (H R n : ℕ)

abbrev Slice (n : ℕ) := Fin (n^3)
abbrev History := Slice n → T.Sol R
abbrev String (f : T.Face R) := Slice n → T.D f.1
abbrev Leg := T.Face R × T.Pole
abbrev alph (i : T.Leg R) := T.String R n i.1
abbrev Boundary := ∀ i, T.alph R n i

scoped instance : Fintype (T.Boundary R n) :=
  Pi.instFintype (β := T.alph R n)

def symbol (f) (z : T.History R n) : T.String R n f := fun s => (z s).val f

def report (z : T.History R n) : T.Boundary R n := fun i => T.symbol R n i.1 z

lemma report_inj : Function.Injective (T.report R n) :=
  fun _ _ e => funext fun s => Subtype.ext (funext fun f =>
    congrFun (congrFun e (f, T.best 0)) s)

def copied (b : T.Boundary R n) : ℂ :=
  if b ∈ Set.range (T.report R n) then 1 else 0

def objectAt (s : T.Leg R → Plane) := Mid.obj (T.alph R n) s (T.copied R n)

local instance : Fintype (T.History R n) := Fintype.ofFinite _

lemma hist (s) : Hist (T.objectAt R n s) (T.report R n) := by
  intro (g : T.Boundary R n → ℂ)
  change ∑ x, T.copied R n x * g x = ∑ z, g (T.report R n z)
  simp only [copied, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun z _ => T.report R n z)
  · simp
  · exact fun _ _ _ _ e => T.report_inj R n e
  · intro b hb
    obtain ⟨z, rfl⟩ := (Finset.mem_filter.mp hb).2
    exact ⟨z, Finset.mem_univ _, rfl⟩
  · intros; rfl

def ends (i : T.Leg R) : Bool → Plane
  | false => T.face R i.1
  | true => T.echo H R i.1 i.2

def start := T.objectAt R n (fun i => T.face R i.1)
def proxy := T.objectAt R n (fun i => T.echo H R i.1 i.2)
def center := T.objectAt R n (fun i => Mid.center (T.ends H R i))

lemma history_bits : bits (T.History R n) = n^3 * bits (T.Sol R) := by
  rw [bits_fun]; simp [Slice]

lemma string_bits (f) : bits (T.String R n f) = n^3 * bits (T.D f.1) := by
  rw [bits_fun]; simp [Slice]

def supply := bits (T.Sol R) * width (T.core H R) + T.surcharge H R

lemma supplied :
    FTP (T.proxy H R n).L (T.proxy H R n).T (n^3 * T.supply H R) := by
  have h : Hist (T.proxy H R n) (T.report R n) := T.hist R n _
  have ne : (T.core H R).Nonempty := T.ring_nonempty _
  have made := Hist.supplied (T.String R n) h ne (T.symbol R n) (T.more H R)
    (fun _ => Finset.subset_union_left)
    (fun s _ _ v i e => v.2 i.1 (Finset.mem_univ _) (by
      rw [e]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i.2))))
  refine (congrArg (FTP _ _) ?_).mp made
  rw [history_bits, supply, surcharge, mul_add, Finset.mul_sum]
  exact congrArg₂ (·+·) (by ring)
    (Finset.sum_congr rfl fun f _ => by rw [string_bits]; ring)

lemma reaches (f : T.Face R) (v) (np : ¬ T.pivot (T.label v) f.1) :
    Mid.center (T.ends H R (f, v)) = T.target H R v := by
  rw [Mid.center, ends, ends, echo, ite_eq_right np, midpoint_eq_smul_add, target]
  rw [invOf_eq_inv]; module

def payoff := bits (T.Sol R) * width (T.shell H R)
def upConst := 10 * Fintype.card T.Pole * n^3 * bits T.X

lemma sol_bits_le : bits (T.Sol R) ≤ T.skin R * bits T.X := by
  rw [← rim_bits, T.sol_bits R 0, bits_pi]
  exact Finset.sum_le_sum fun _ _ => by split; exact bits_nonneg _; exact le_rfl

lemma ready :
    (T.center H R n).Ready (n^3 * T.payoff H R) (T.skin R * T.upConst n) := by
  have h : Hist (T.center H R n) (T.report R n) := T.hist R n _
  have ne : (T.shell H R).Nonempty := T.ring_nonempty _
  have key : ∀ s ∈ T.shell H R, ∀ x y, (T.center H R n).L.rel s
      (T.report R n x) (T.report R n y) → x = y := by
    intro s hs x y e
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    funext j
    exact T.sol_inj R (T.label v) _ _ fun f np =>
      congrFun (e (f, v) (T.reaches H R f v np).symm) j
  refine (h.ready ne key).mono (by rw [history_bits, payoff]; exact le_of_eq (by ring)) ?_
  rw [bits_fun, Nat.card_eq_fintype_card, Fintype.card_coe, history_bits, upConst]
  calc
    _ ≤ 10 * (Fintype.card T.Pole * (n^3 * (T.skin R * bits T.X))) := by
      have := bits_nonneg (T.Sol R)
      gcongr
      · exact Finset.card_image_le.trans (Finset.card_univ.le)
      exact T.sol_bits_le R
    _ = _ := by ring

lemma emb (hn : (1 : ℝ) ≤ n) (hb : bits T.X ≤ n) (i : T.Leg R) :
    Nonempty (T.alph R n i ↪ Mid.Letters n) := by
  have bd : bits (T.D i.1.1) ≤ n := by
    rw [bits_pi] at hb
    exact le_trans (Finset.single_le_sum (fun _ _ => bits_nonneg _) (Finset.mem_univ _)) hb
  have b : bits (T.alph R n i) ≤ (n:ℝ)^30 := by
    rw [alph, string_bits]
    calc
      _ ≤ (n:ℝ)^3 * n := by gcongr
      _ = (n:ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn (by decide)
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ), ← rpow_bits, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast, Nat.cast_pow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) b

def legConst : ℝ := Fintype.card T.Port * (Fintype.card T.Pole : ℝ)

lemma leg_count : (Fintype.card (T.Leg R) : ℝ) = T.skin R * T.legConst := by
  rw [Fintype.card_prod, Nat.cast_mul, card_face, mul_assoc, legConst]

def toll := 2*(1+π)*T.span H*T.legConst*T.skinConst
def volume := (n:ℝ)^3 * T.vol R

lemma toll_bound (hr : 1 ≤ R) {δ : ℝ} (h : T.toll H ≤ δ*n) :
    2*(1+π)*(R*T.span H)*n^2 * Fintype.card (T.Leg R) ≤ δ*T.volume R n := by
  rw [leg_count]
  calc
    _ = (R*T.skin R) * (2*(1+π)*T.span H*T.legConst*n^2) := by ring
    _ ≤ (T.vol R*T.skinConst) * _ := mul_le_mul_of_nonneg_right (T.skin_bound R hr)
      (by unfold legConst; have := T.span_pos H; positivity)
    _ = T.toll H * (n^2 * T.vol R) := by unfold toll; ring
    _ ≤ δ*n * (n^2 * T.vol R) := mul_le_mul_of_nonneg_right h
      (mul_nonneg (sq_nonneg _) (T.vol_nn _))
    _ = _ := by unfold volume; ring

lemma routed (D : Mid.Box n) (hr : 1 ≤ R) (hn : (1:ℝ) ≤ n)
    (hb : bits T.X ≤ n) {ε : ℝ} (ht : T.toll H ≤ ε/2*n)
    (budget : T.supply H R ≤ 2*T.payoff H R - T.vol R*(T.w - ε/2)) :
    Cash (T.start R n).L (T.start R n).T (T.volume R n * (T.w - ε))
      (T.skin R * (2*T.upConst n)) (T.skin R * (2*Mid.load D * T.legConst)) := by
  have rad : 0 < (R:ℝ)*T.span H := mul_pos (by exact_mod_cast Nat.succ_le_iff.mp hr) (T.span_pos _)
  have hu (i) (b) : ‖T.ends H R i b‖ ≤ (R:ℝ)*T.span H := by
    cases b
    · exact T.face_le H R i.1
    exact T.echo_le H R i.1 i.2

  have rt := Mid.route (X := T.alph R n) D (fun i => (T.emb R n hn hb i).some)
    (T.ends H R) (T.copied R n) rad hu (T.supplied H R n) (T.ready H R n)
    (fun _ => by unfold copied; split <;> simp)
  refine rt.mono ?_ (le_of_eq (by ring)) (le_of_eq (by rw [leg_count]; ring))
  have bd := T.toll_bound H R n hr ht
  unfold volume at bd ⊢
  linarith only [bd, mul_le_mul_of_nonneg_left budget (pow_nonneg (Nat.cast_nonneg n) 3)]

open Filter

lemma ev_ge (x : ℝ) : ∀ᶠ r : ℕ in atTop, x ≤ r :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

lemma skin_small (hn : (1:ℝ) ≤ n) {ε : ℝ} (he : 0 < ε) (c : ℝ) :
    ∀ᶠ R in atTop, T.skin R * c ≤ ε * T.volume R n := by
  filter_upwards [eventually_ge_atTop 1, ev_ge (T.skinConst * |c| / ε)] with R hr hc
  have rp : (0:ℝ) < R := by exact_mod_cast Nat.succ_le_iff.mp hr
  apply le_of_mul_le_mul_left _ rp
  calc
    _ ≤ (R*T.skin R) * |c| := by rw [← mul_assoc]; gcongr; exact mul_nonneg rp.le (T.skin_nn _); exact le_abs_self _
    _ ≤ T.vol R * (T.skinConst * |c|) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (T.skin_bound R hr) (abs_nonneg _)
    _ ≤ T.vol R * (R * ε) := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hc) (T.vol_nn R)
    _ = R * (ε * T.vol R) := by ring
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_left (T.vol_nn R) (one_le_pow₀ hn)

open MixedTate.Obstruction.Relay

lemma cash (relay : Principle) {ε : ℝ} (he : 0 < ε) :
    ∃ R n, 1 ≤ R ∧ 1 ≤ n ∧
      Cash (T.start R n).L (T.start R n).T (T.volume R n * (T.w - ε))
        (ε*T.volume R n) (ε*T.volume R n) := by
  obtain ⟨H, h⟩ := T.width_budget (half_pos he)

  obtain ⟨n, hn, hb, hd, ht⟩ := ((ev_ge 1).and ((ev_ge (bits T.X)).and
    ((ev_ge (10^8)).and (ev_ge (T.toll H / (ε/2)))))).exists
  obtain ⟨D⟩ := Mid.boxes relay n hd
  obtain ⟨R, hr, hu, hm⟩ := ((eventually_ge_atTop 1).and
    ((T.skin_small n hn he (2*T.upConst n)).and
      (T.skin_small n hn he (2*Mid.load D * T.legConst)))).exists
  refine ⟨R, n, hr, by exact_mod_cast hn,
    (T.routed H R n D hr hn hb (ε := ε)
      ((div_le_iff₀' (half_pos he)).mp ht) ?_).mono le_rfl hu hm⟩
  simpa only [supply, payoff, mul_assoc] using h R hr

end Tile
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow
