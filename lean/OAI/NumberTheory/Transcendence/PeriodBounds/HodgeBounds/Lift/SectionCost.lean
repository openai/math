module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.CompletionCost
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.ModeShifts
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Billing

Application of C12 and scalar-mode costs.
especially sibling cost estimate JetCost.EbbProof.estimate;
and MetricFlow,QuotientMetricLaws on spectator extension.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
open SurfaceMetric SurfaceEnergy SurfaceEnergy.JetCost Filter _root_.Topology TopologicalSpace
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT
open scoped Kronecker

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
variable {F : ThermalInput} {L : ℝ} {d m : F.ι → ℕ+}
  {r : Roof p} {x y : r.T} {l : ℝ} {X : Safe F.C.mood} {ρ : Labels X r}
  {A : Bridge X d} {T : TransferMatrix X.post d m}

lemma hands_addDeck (Z : Safe F.C.mood) (ρ : Labels X r) :
    hands (addDeck Z ρ) = fun γ => hands ρ γ ⨷ (idG : Z.post ⇝ Z.post) := by
  funext γ
  unfold hands
  rw [MatrixIso.perm_idG, MatrixIso.perm_par]
  rfl

lemma outrig_eq (Z : Safe F.C.mood) (T : TransferMatrix X.post d m) :
    outrig Z T = berth Z.post T := by
  funext i
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  rw [berth_apply]
  rfl

-- As in QuotientMetricLaws.wake_mix
lemma tie_joint (X Z : Safe F.C.mood) (M : Rope F d m) :
    tie (X ◇ Z) M = berth Z.post (tie X M) := by
  funext i
  ext ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  rw [berth_apply]
  simp [tie, onModes, Matrix.one_apply, ← ite_and]
  exact if_congr and_comm rfl rfl

lemma Waybill.berth (h : Waybill r x y l L ρ A T) (Z : Safe F.C.mood) :
    Waybill r x y l L (addDeck Z ρ) (berth Z.post A) (berth Z.post T) where
  mill := h.mill
  passage := hands_addDeck Z ρ ▸ h.passage.berth Z.post
  principal := fare_berth _ h.principal
  fare := fare_berth _ h.fare
  factor := by
    obtain ⟨P,Q,hp,hq,f⟩ := h.factor
    refine ⟨P,Q,hp,hq,f.mono fun i hi => ?_⟩
    rw [tie_joint, tie_joint]
    simp only [JetCost.berth]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, mul_one, mul_one, hi]

lemma Waybill.easy (h : Waybill r x y l L ρ A T) : Easy (Joint X d) (Joint X d) A :=
  .of (.refl _) h.fare

lemma Load.easy {c : ℝ} {P : Rope F d m} (h : Load c P) :
    Easy (rigging F d) (rigging F m) P :=
  .of (h.left.span.peer h.right.span) h.fare

lemma Load.tie_easy {c : ℝ} {P : Rope F d m} (h : Load c P) (X : Safe F.C.mood) :
    Easy (Joint X d) (Joint X m) (tie X P) :=
  h.easy.ampLeft _

section Ledger

variable {Y : Type 1}

structure Ledger (X : Safe F.C.mood)
    (cost : {d m : F.ι → ℕ+} → Y → Y → TransferMatrix X.post d m → ℝ) : Prop where
  nonneg {d m : F.ι → ℕ+} {A : _} (h : Easy (Joint X d) (Joint X m) A) (a b : Y) : 0 ≤ cost a b A
  mul {d m : F.ι → ℕ+} {n} {A : _} {B} (h : Easy (Joint X d) (Joint X m) A)
      (k : Easy (Joint X m) (Joint X n) B) (a b c : Y) :
    cost a c (fun i => B i * A i) ≤
      F.b.ratio (Joint X m).bulk (Joint X n).bulk * cost a b A + cost b c B
  add {d m : F.ι → ℕ+} {A : _} {B} (h : Easy (Joint X d) (Joint X m) A)
      (k : Easy (Joint X d) (Joint X m) B) (a b : Y) :
    cost a b (A+B) ≤ cost a b A + cost a b B
  negligible {d m : F.ι → ℕ+} {A : _} (h : Easy (Joint X d) (Joint X m) A)
      (n : ∀ r, Fare (waters F) A r) (a b : Y) : cost a b A = 0
  scalar {d m : F.ι → ℕ+} {c} {P : Rope F d m} (h : Load c P) (a : Y) :
    cost a a (tie X P) ≤ c

variable {cost : {d m : F.ι → ℕ+} → Y → Y → TransferMatrix X.post d m → ℝ}

lemma Ledger.congr_le (led : Ledger X @cost) {B C : TransferMatrix X.post d m}
    (k : Easy (Joint X d) (Joint X m) C) (e : ∀ᶠ i in F.b.U, B i = C i) (a b : Y) :
    cost a b B ≤ cost a b C := by
  have n (r : ℝ) : Fare (waters F) (B-C) r :=
    Fare.zero.congr (e.mono fun _ he => by rw [Pi.sub_apply, he, sub_self])
  have s := Easy.of k.peer (n 0)
  simpa [led.negligible s n] using led.add s k a b

lemma Ledger.split (led : Ledger X @cost) (h : Waybill r x y l L ρ A T)
    (a b : Y) {J : ℝ} (fee : 2 * Real.pi * broad F m * cost a b T ≤ J) :
    BillSplit L (broad F d) (broad F m) (cost a b A) (cost a b T) J := by
  have et := h.passage.easy
  have nt := led.nonneg et a b
  have wd : 0 < broad F d := h.mill.left.pos
  have wm : 0 < broad F m := h.mill.right.pos
  refine ⟨led.nonneg h.easy a b, nt, le_trans (by positivity) fee, ?_, ?_⟩
  · refine (le_div_iff₀' (by positivity : 0 < 2*Real.pi*broad F d)).2 ?_
    refine le_trans (le_of_eq ?_) fee
    field_simp
  · obtain ⟨P,Q,hp,hq,e⟩ := h.factor
    have ep := hp.tie_easy X
    have eq := hq.tie_easy X
    refine (led.congr_le ((eq.mul et).mul ep) e a b).trans ?_
    refine (led.mul ep (eq.mul et) a a b).trans ?_
    rw [show F.b.ratio _ _ = 1 from Pace.ratio_self .., one_mul]
    refine (add_le_add (led.scalar hp a) (led.mul et eq a b b)).trans ?_
    rw [show F.b.ratio _ _ = broad F m / broad F d from
      (h.mill.right.span.boost X.post).ratio_to (h.mill.left.span.boost X.post)]
    refine (add_le_add le_rfl (add_le_add le_rfl (led.scalar hq b))).trans ?_
    exact le_of_eq (by ring)

end Ledger

section Stable

variable [InterpolationSystem]

lemma seat (X : Safe F.C.mood) :
    Ledger X fun {d m} (a b : {x : LocusState (waters F) X.post // Ample x}) =>
      sLeak (tow a.val d) (tow b.val m) where
  nonneg h a b := h.sLeak_nonneg (a.property.pad _) (b.property.pad _)
  mul h k a b c := h.sLeak_mul k (a.property.pad _) (b.property.pad _) (c.property.pad _)
  add h k a b := h.sLeak_add k (a.property.pad _) (b.property.pad _)
  negligible h n a b := h.sLeak_negligible (a.property.pad _) (b.property.pad _) n
  scalar h a := (sLeak_scalar h.easy.peer h.fare a.property).trans (max_le le_rfl h.nonneg)

lemma Load.freight {c : ℝ} {P : Rope F d m} (h : Load c P) : Freight c P where
  easy := h.easy
  bound {X _} ha := (seat X).scalar h ⟨_,ha⟩
  aid {X Z _} ha := by
    rw [(h.tie_easy X).sLeak_modes ha ha]
    let Y := Z.safe F.C.mood
    rw [show berth Z (tie X P) = _ from (tie_joint X Y P).symm]
    exact (seat (X ◇ Y)).scalar h ⟨_,ha⟩

variable [Ferry.{1}]

lemma Waybill.split (h : Waybill r x y l L ρ A T)
      {Y : Type 1} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
      {loc : Y → LocusState (waters F) X.post} (host : Hosted loc)
      {a b : LocusState (waters F) X.post} (ha : Ample a) (hb : Ample b)
      {f g : deck r.b → Y}
      (hf : ∀ γ, loc (f γ) = run (X := LocusState (waters F)) (hands ρ γ) a) (hg : ∀ γ, loc (g γ) = run (X := LocusState (waters F)) (hands ρ γ) b) :
    BillSplit L (broad F d) (broad F m)
      (sLeak (tow a d) (tow b d) A)
      (sLeak (tow a d) (tow b m) T)
      (r.tab x y l f g) := by
  refine (seat X).split h ⟨a,ha⟩ ⟨b,hb⟩ ?_
  exact (Ferry.rule h.passage).bound host ha hb (a := Sum.elim f g)
    (by ext (γ|γ); exact hf γ; exact hg γ)

lemma Waybill.splitter (h : Waybill r x y l L ρ A T) : Splitter r x y l L ρ A T where
  easy := h.easy
  easyT := h.passage.easy
  bound := fun host _ _ ha hb _ _ hf hg => h.split host ha hb hf hg
  aid {Z _ _ _ _ _ _} host _ _ ha hb _ _ hf hg := by
    rw [h.easy.sLeak_modes ha hb, h.passage.easy.sLeak_modes ha hb]
    exact (h.berth (Z.safe F.C.mood)).split host ha hb
      (by rw [hands_addDeck]; exact hf) (by rw [hands_addDeck]; exact hg)

end Stable

public theorem Purser.of_prerequisites [Ferry.{1}] : Purser where
  load h := h.freight
  split h := h.splitter

section Whole

variable [InterpolationSystem] {M : Mask (Safe F.C.mood)} [Mask.Full M]
  {N : Nook F.C M} {I : N.D → Type 1}

lemma seatAll (o : AmplifiedTransferBounds (I := I)) (X : Safe F.C.mood) :
    Ledger X fun {d m} (a b : Whole F.C N I X) =>
      wLeak (plus a (modes F.b d)) (plus b (modes F.b m)) where
  nonneg h _ _ := (o.quote h _ _).nonneg
  mul {_ m _ _ _} h k _ b _ := ((o.quote h _ (plus b (modes F.b m))).mul _ k).2
  add h k _ _ := ((o.quote h _ _).add k).2
  negligible h n _ _ := (o.quote h _ _).negligible n
  scalar h a := (o.scalar h.easy h.fare a).trans (max_le le_rfl h.nonneg)

lemma high (o : AmplifiedTransferBounds (I := I)) : HighSeas N I where
  load h _ a := (seatAll o _).scalar h a
  split {_ _ _ _ _ _ _ _ _ _ _ _ X ρ _ _} h a b := by
    let U := fun γ => AdmissibleGate.perm (X := X) (ρ γ)
    exact (seatAll o X).split h a b ((o.ferry (U := U) (V := U) h.passage).transport a b)

end Whole

public theorem Outrigger.of_prerequisites (ho : AmplifiedTransport) : Outrigger where
  extend h Z := by rw [outrig_eq, outrig_eq]; exact h.berth Z
  high N I := Lift.high (ho.choose_spec N I)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
