module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Stretch
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Energy
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.Transcendence.Compiler.Samples

/-!
## The two-step protocol obstruction

A stretch in each slot pulls loss on a tube at time 1/2 back to a
local stumble over a tube at time 0. With enough stretches ending
in frequent terminal clouds, we get loss over the starting tube.
This rules out the protocol.

There are two loads: the stretch load must be fixed before p; the
terminal load may depend on p and determines how large the alphabet
must be. Length asymptotics after fixing all data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open L Compiler Slots MatrixApprox Matrix Filter
open Fintype (card)
open Real (exp)

namespace Experiment

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℂ_[p]

section
open Arith Local

/-! ### The Gaussian tape is stretchable -/

lemma small_unit {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L]
    {d : ℕ} (hd : 0 < d) (h : d < p) : ‖(d:L)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd h))

private lemma center_good {t : Tape qbar} {a : ℚ} {H : ℝ}
    (ht : t.Special a H) (hp : H < p) (hp4 : 4 < p) (κ : qbar →+* Qpbar p)
    (i j : ℕ) : ‖κ (t.center i j)‖ ≤ 1 ∧ κ (t.center i j) ∈ unram p := by
  obtain ⟨d,ι,hd,hdH,hι,G⟩ := ht.gaussian
  constructor
  · refine (norm_le_denomCost hd.ne' (G.isIntegral hι i j) κ).trans ?_
    rw [denomCost_eq_zero (small_unit hd (Nat.cast_lt.mp (hdH.trans_lt hp))), Real.exp_zero]
  · have hm : κ ι ∈ unram p := by
      apply root_mem_unram (Nat.not_dvd_of_pos_of_lt (by decide) hp4)
      rw [← map_pow, show 4 = 2*2 from rfl, pow_mul, Tape.sq_of_I hι, neg_one_sq, map_one]
    obtain ⟨s,s',eq⟩ := G i j
    rw [mul_comm, ← eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')] at eq
    rw [eq, map_div₀, map_add, map_mul, map_intCast, map_intCast, map_natCast]
    exact div_mem (add_mem (intCast_mem ..) (mul_mem (intCast_mem ..) hm)) (natCast_mem ..)

lemma can_pair {t : Tape qbar} {a : ℚ} {H : ℝ}
    (ht : t.Special a H) (hp : H < p) (hp4 : 4 < p)
    (κ : qbar →+* K) (q ℓ : ℕ) (σ : GQ) :
    ∃ σ' : GQ, Tape.PPair
      (t.map (κ.comp σ.toRingHom)) (t.map (κ.comp σ'.toRingHom)) q ℓ := by
  let v := algebraMap (Qpbar p) K
  obtain ⟨κ',rfl⟩ : ∃ κ', κ = v.comp κ' := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (qbar →+* Qpbar p))
    obtain ⟨g,hg⟩ := Emb.exists_comp_galois (v.comp e) κ
    exact ⟨e.comp g.toRingHom,hg.symm⟩
  obtain ⟨φ,hφ⟩ := exists_geoFrob p
  let σ' := resQ κ' (φ ^ ℓ) * σ
  let x (g : GQ) (i j : ℕ) := κ' (g (t.center i j))
  have good (g : GQ) (i j : ℕ) : ‖x g i j‖ ≤ 1 ∧ x g i j ∈ unram p :=
    center_good ht hp hp4 (κ'.comp g.toRingHom) i j
  have size (g : GQ) (i j : ℕ) : ‖v (x g i j)‖ ≤ 1 := by
    rw [norm_algebraMap']
    exact (good g i j).1
  refine ⟨σ',rfl,rfl,fun i _ j _ => size σ i j, fun i _ j _ => size σ' i j, fun i _ j _ => ?_⟩
  change ‖v (x σ' i j) ^ _ - v (x σ i j)‖ ≤ _
  rw [← map_pow, ← map_sub, norm_algebraMap', ← zpow_neg_one]
  apply norm_le_zpow_of_mem_unram (sub_mem (pow_mem (good σ' i j).2 _) (good σ i j).2)
  have : x σ' i j = (φ ^ ℓ) (x σ i j) := resQ_apply _ _ _
  rw [this, neg_add_cancel, zpow_zero]
  exact hφ.pow ℓ _ (good σ i j).1

end

/-! ### Slot recovery -/

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {ρ : GQ →* GL T ZHat} {c : Costs} {n : ℕ} [NeZero n]

section

variable (w : Kit C c) (b : Block C ρ n)
  (κ : qbar →+* ℂ_[p]) (A : GL T ℂ_[p]) (g : GQ)

/-- A single stretched slot at one length. For any tape conjugation
there is a new tape conjugation; all instruction coefficients may
need substitution. Multiplicities are built into the recovery. -/
def Recovers (k ℓ : ℕ) (X R : ℝ) (m : ℕ) : Prop :=
  ∀ σ, ∃ (σ' : GQ) (mutate : (ℕ → K) → (ℕ → K)),
    ∀ u {z a}, ‖z‖ ≤ R → (∀ j, ‖a j‖ ≤ 1) →
      MatSmall (c.H * m) (w.cell b 0 k m κ σ u z a) ∧
      CloseFrom
        (c.rho X * ((p^ℓ * m : ℕ):ℝ) * Slot.vol T F (Bott F n) c.B k)
        (-(c.K X * m)+1)
        (stack fun _ : Fin (p^ℓ) => w.cell b 0 k m κ σ u z a)
        (stack fun _ : Fin 1 => w.cell b 0 k (p^ℓ * m) κ σ'
          (labAct ρ (g^ℓ) u) ((A^ℓ).val *ᵥ z) (mutate a))

def multiplier := 16 * ((w.tape.depth:ℝ) + 1) * (w.sc.len + 1) * (C.Q.natDegree + 1)

/-- The two charges at stretch load X. -/
def Loadable (X : ℝ) (p : ℕ) : Prop :=
  c.H < p ∧ 4 < p ∧ ∃ δ : ℝ, 0 < δ ∧ multiplier w * δ = c.rho X ∧
    c.K X ≤ Real.log p * δ / 2

variable {X : ℝ}

lemma loadable (hX : 1 ≤ X) : ∀ᶠ p : ℕ in atTop, Loadable w X p := by
  let δ := c.rho X / multiplier w
  have hm : 0 < multiplier w := by unfold multiplier; positivity
  have hδ : 0 < δ := div_pos (c.rho_pos hX) hm
  have ht : Tendsto (fun p : ℕ => Real.log p * δ / 2) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hδ).atTop_div_const
      (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop c.H),
    eventually_gt_atTop 4, ht.eventually (eventually_ge_atTop (c.K X))]
    with p hp hp4 hk
  exact ⟨hp,hp4,δ,hδ,mul_div_cancel₀ _ hm.ne',hk⟩

variable {w b κ A g}

lemma recovers (h : Loadable w X p) (str : Stretches b κ A g)
    {k : ℕ} (hk : 0 < k) (ℓ : ℕ) (R : ℝ) :
    ∀ᶠ m in atTop, Recovers w b κ A g k ℓ X R m := by
  obtain ⟨hp,hp4,δ,hδ,hr,hK⟩ := h
  obtain ⟨mutate,hmut⟩ := str 0 w.sc k ℓ _ (Slot.vol_cap c.two_le hk w.len) δ hδ
  have small := w.finite_good b 0 k κ (fun d hd hdH =>
    small_unit hd (Nat.cast_lt.mp (hdH.trans_lt hp))) R
  filter_upwards [hmut (max R 1),small] with m hm sm σ
  obtain ⟨σ',pair⟩ := can_pair w.special hp hp4 κ w.sc.len ℓ σ
  refine ⟨σ',mutate,fun u {z a} hz ha => ⟨sm σ u hz ha, ?_⟩⟩
  have close := hm u z a (le_max_of_le_left hz)
    (fun j => le_max_of_le_right (ha j)) _ _ pair
  refine (close.trans_submatrix (f:=Prod.mk 0) (j:=Prod.mk 0) ?_).mono ?_ ?_
  · ext i j
    rw [submatrix_apply, stack_apply]
    exact (ite_eq_left (by rfl)).symm
  · rw [Nat.cast_mul, Nat.cast_pow, ← hr, mul_assoc _ _ (m:ℝ)]
    exact le_rfl
  · linarith only [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg m)]

end

/-! ### Across slots -/

variable {s f k m : ℕ} {I J : Type}

local notation "B" => T × Fin s
local notation "here" => algebraMap qbar ℂ

def labels (u : I → Fin s → T → ZMod n) (i : I) (x : B) : QZ :=
  QZ.ofZMod n (u i x.2 x.1)

omit [Fintype T] [DecidableEq T] in
lemma exists_labels {v : I → B → QZ} (hv : n • v = 0) :
    ∃ u : I → Fin s → T → ZMod n, labels u = v := by
  choose u hu using fun i => QZ.exists_ofZMod_vec (x:=v i) (congrFun hv i)
  exact ⟨fun i r j => u i (j,r), funext hu⟩

lemma labels_across (ρ : GQ →* GL T ZHat) (σ : GQ)
    (u : I → Fin s → T → ZMod n) (i : I) :
    labels (fun j r => labAct ρ σ (u j r)) i =
      mv (across s (ρ σ)).val (labels u i) := by
  funext ⟨j,r⟩
  exact (congrFun (map_labAct ρ σ (u i r)) j).trans
    (mv_blockDiagonal (fun _ => (ρ σ).val) (labels u i) j r).symm

lemma labels_stretches (ρ : GQ →* GL T ZHat) (g : GQ) (f : ℕ)
    (u : I → Fin s → T → ZMod n) (i : I) :
    labels (fun j r => labAct ρ (g ^ (r.val*f)) (u j r)) i =
      mv (stretches s f (ρ g)).val (labels u i) := by
  funext ⟨j,r⟩
  have h := congrFun (map_labAct ρ (g^(r.val*f)) (u i r)) j
  rw [map_pow] at h
  exact h.trans (mv_blockDiagonal (fun r : Fin s => (ρ g ^ (r.val*f)).val)
    (labels u i) j r).symm

lemma sample_across (P : GL T ℂ) (d : B → ℚ) (z : B → ℂ) :
    samplePt (across s P) d z =
      (fun x => samplePt P (fun j => d (j,x.2)) (fun j => z (j,x.2)) x.1) := by
  funext ⟨j,r⟩
  apply congrArg ((d (j,r) : ℂ) + ·)
  rw [← map_inv, ← mv_eq_mulVec, ← mv_eq_mulVec]
  exact mv_blockDiagonal (fun _ => P⁻¹.val) z j r

variable [Fintype J]

lemma stretches_dr (A : GL T K) (M : Matrix B B K)
    (N : Matrix B J K) (L : Matrix J B K)
    (fact : (stretches s f A).val * M = N * L)
    (x : I → B → K) (i : I) (r : Fin s) :
    dr id N (fun i => L *ᵥ x i) i r =
      (A ^ (r.val*f)).val *ᵥ dr id M x i r := by
  funext j
  change (N *ᵥ (L *ᵥ x i)) (j,r) = _
  rw [mulVec_mulVec, ← fact, ← mulVec_mulVec, ← mv_eq_mulVec, ← mv_eq_mulVec _ (dr id M x i r)]
  exact mv_blockDiagonal (fun r : Fin s => (A ^ (r.val*f)).val) _ _ _

/-- Multiplicities. -/
def copies (p f : ℕ) (r : Fin s) := p ^ (r.val*f)

lemma copies_pos (r : Fin s) : 0 < copies p f r :=
  pow_pos (Fact.out : p.Prime).pos _

/-! ### The games -/

variable [Fintype I] [DecidableEq I] {M X Y H : ℝ}
  (w : Kit C c) (b : Block C ρ n)
  {κ : qbar →+* ℂ_[p]} {A : GL T ℂ_[p]} {g : GQ}
  {Λ : Matrix (T × Fin s) (T × Fin s) qbar} {L : Tube (T × Fin s) J}
  {u : I → Fin s → T → ZMod n}

local notation "sol" => Tube.solid Λ
local notation "d" => copies (s:=s) p f

open Timing (start finish)
open Arith (Often)

omit [Fact p.Prime] in
/-- A good cloud prevents loss at the starting tube. -/
lemma start_open (hk : 0 < k) (count : card I ≤ k ^ (card T * card (Fin s)))
    (hH : H ≤ c.B) {h : ℝ}
    (good : Good (across s C.P) H 0 k (labels u) (Λ.map qbar.val) h) :
    ∀ᶠ m in atTop, ∀ e : Engine T F (Fin s) c k m,
      e.Valid n (start m d) 1 → ¬ e.Loss w b 0 (start m d) 0 u id sol := by
  obtain ⟨l,x,hl,_,res⟩ := good
  simp_rw [sample_across] at res
  obtain ⟨D,hD,stock⟩ := ((eventually_gt_atTop 0).and (w.stocks b 0 hk le_rfl)).exists
  have ht : Tendsto (fun m : ℕ => exp (m/D)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hD)
  have hz : ∀ᶠ m : ℕ in atTop,
      ∀ i r, ‖dr id (Λ.map qbar.val) x i r‖ ≤ exp (m/D) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => ht.eventually (eventually_ge_atTop _)
  filter_upwards [stock,hz,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop h)]
    with m stock hz hm e valid
  exact e.not_loss le_rfl valid count stock Λ (l:=fun i r j => l i (j,r))
    (fun i r j => (hl i (j,r)).mono hH) x hz (res.mono hm)

def EndTerm (C : Core T F) (H : ℝ) (k : ℕ)
    (v : I → B → QZ) (L : Tube B J) : Prop :=
  ∀ Z, Terminal (across s C.P) H 0 k v (L.fill here Z)

/-- Frequent terminal votes from a fixed label array. -/
def EndVotes (C : Core T F) (ρ : GQ →* GL T ZHat) (H : ℝ) (k : ℕ)
    (v : I → B → QZ) (L : Tube B J) : Prop :=
  Often (1/H) fun τ => L.coeff.map τ = L.coeff ∧
    EndTerm C H k (fun i => mv (across s (ρ τ)).val (v i)) L

/-- Terminal votes force loss at the second tube. -/
lemma finish_loss (L : Tube B J)
    (count : card I ≤ k ^ (card T * card (Fin s)))
    (hH : 1 ≤ H) (hH' : H ≤ c.B)
    (step : Costs.Step M (1/2) 1 H Y)
    (hk : c.threshold Y ≤ k) (hd : ∀ r, d r ≤ M) :
    ∀ᶠ m in atTop, ∀ e : Engine T F (Fin s) c k m, e.Valid n (start m d) 1 →
      ∀ u : I → Fin s → T → ZMod n, EndVotes C ρ H k (labels u) L →
        e.Loss w b 0 (finish m d) (1/2) u id L := by
  have kp := c.k_pos ((c.le_threshold _).trans hk)
  obtain ⟨D,hD,stock⟩ := ((eventually_gt_atTop 0).and (w.stocks b 0 kp step.ge)).exists
  have ht : Tendsto (fun m : ℕ => exp (m/D)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hD)
  have along (r : Fin s) : Tendsto (fun m => (finish m d).len r) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (copies_pos r)) tendsto_id
  filter_upwards [
    eventually_all.mpr fun r => (along r).eventually stock,
    eventually_all.mpr fun r => (along r).eventually (w.fixed_light b 0 kp L),
    eventually_all.mpr fun r =>
      (ht.comp (along r)).eventually (eventually_ge_atTop (L.boundAt here))]
    with m stock light bound e valid u votes
  have valid' := valid.finish copies_pos hd
  apply e.transfer step valid' light none here
  unfold EndVotes at votes
  refine votes.mono le_rfl (fun τ ⟨fix,term⟩ => ⟨fix,?_⟩)
  intro σ Z hZ x hx a ha
  simp_rw [← labels_across] at term
  obtain ⟨l,hl,thin⟩ := term Z
  simp_rw [sample_across] at thin
  refine e.terminal step valid' count hk stock (l:=fun i r j => l i (j,r))
    (fun i r j => (hl i (j,r)).mono hH')
    (fun i r => (L.fixed_bound here id hZ hx i r).trans (bound r)) ?_
    ((thin x).mono kp (zero_lt_one.trans_le hH) (hH'.trans c.B_le)) σ ha
  intro i r
  convert Real.exp_nonneg _ using 1
  exact norm_eq_zero.mpr (sub_self _)

def Factors (κ : qbar →+* K) (A : GL T K) (f : ℕ) (Λ : Matrix B B qbar)
    (L : Tube B J) : Prop :=
  ∃ Z L', (stretches s f A).val * Λ.map κ = L.fill κ Z * L'

variable {w b}

/-- Pulling loss back along the stretch to get a local stumble.
This is where the column-space factorization enters. -/
lemma slips (count : card I ≤ k ^ (card T * card (Fin s)))
    (step : Costs.Step 1 0 (1/2) H X)
    (fact : Factors κ A f Λ L)
    (recovers : ∀ r : Fin s, Recovers w b κ A g k (r.val*f) X ((sol).boundAt κ) m)
    {e : Engine T F (Fin s) c k m} (valid : e.Valid n (start m d) 1)
    (loss : e.Loss w b 0 (finish m d) (1/2)
      (fun i r => labAct ρ (g ^ (r.val*f)) (u i r)) id L) :
    e.Slip w b 0 (start m d) 0 (1/2) X u id sol κ := by
  obtain ⟨Z,L',fact⟩ := fact
  intro σ Y hY x hx a ha
  choose σ' mutate h using fun r => recovers r (σ r)
  have both (i r key) := h r (u i r) ((sol).fixed_bound κ id hY hx i r) (ha r key)
  refine e.bridge step valid count
    (loss κ σ' Z (fun i => L' *ᵥ x i) (fun r key => mutate r (a r key)))
    (fun i r key => (both i r key).1) ?_
  intro i r key
  rw [stretches_dr _ _ _ _ fact]
  exact (both i r key).2

/-- Two-step protocol impossible, in a fixed block and using a general
tube in the second step. Use transfer to force loss even at the start. -/
lemma clash [Nonempty T] [NeZero s] [PackingPrinciple]
    (slots : card (Fin s) ≤ c.B)
    (hH : 1 ≤ H) (hH' : H ≤ c.B)
    (one : Costs.Step 1 0 (1/2) H X)
    (hp : Loadable w X p)
    (two : Costs.Step M (1/2) 1 H Y) (hd : ∀ r, d r ≤ M)
    (hk : c.threshold Y ≤ k)
    (str : Stretches b κ A g)
    (count : card I ≤ k ^ (card T * card (Fin s)))
    {v : I → B → QZ} (hv : n • v = 0)
    {h : ℝ} (good : Good (across s C.P) H 0 k v (Λ.map qbar.val) h)
    (fact : Factors κ A f Λ L)
    (votes : Often (1/H) fun σ =>
      Λ.map σ = Λ ∧ EndVotes C ρ H k
        (fun i => mv (stretches s f (ρ g)).val (mv (across s (ρ σ)).val (v i))) L) :
    False := by
  obtain ⟨u,rfl⟩ := exists_labels hv
  have hk' := (c.le_threshold _).trans hk
  have kp := c.k_pos hk'
  obtain ⟨m,⟨e,valid⟩,startH,endH,light,recover⟩ := (Filter.Eventually.and
    (w.engines n slots hk' («d»:=d) copies_pos)
    ((start_open w b (p:=p) (f:=f) kp count hH' good).and
      ((finish_loss w b L count hH hH' two hk hd).and
        ((w.fixed_light b 0 kp sol).and
          (eventually_all.mpr fun r : Fin s => recovers hp str kp (r.val*f) ((sol).boundAt κ)))))).exists
  apply startH e valid
  apply e.transfer one valid (fun _ => light) (some ⟨p,Fact.out⟩) κ
  simp_rw [← labels_across, ← labels_stretches] at votes
  exact votes.mono le_rfl (fun _ ⟨fix,vote⟩ => ⟨fix,
    slips count one fact recover valid (endH e valid _ vote)⟩)

end Experiment

open Experiment

namespace Experiment

variable {B J : Type}

/-- Tube with all freedom on the right. -/
def wider (J' : Type) (W : Matrix B J qbar) : Tube B (J ⊕ J') :=
  ⟨W.fromCols 0, Sum.isRight⟩

variable {J' : Type} {K : Type} [CommRing K] {W : Matrix B J qbar}

lemma wider_fill (φ : qbar →+* K) (Z : Matrix B (J ⊕ J') K) :
    (wider J' W).fill φ Z = (W.map φ).fromCols (Z.submatrix id Sum.inr) := by
  ext i (j|j) <;> rfl

lemma wider_fill_right (φ : qbar →+* K) (Y : Matrix B J' K) :
    (wider J' W).fill φ (fromCols 0 Y) = (W.map φ).fromCols Y := by
  rw [wider_fill]; rfl

lemma wider_fixed {τ : GQ} (h : W.map τ = W) (J' : Type) :
    (wider J' W).coeff.map τ = (wider J' W).coeff := by
  ext i (j|j) : 1
  · exact congrFun (congrFun h i) j
  · exact map_zero τ

end Experiment

theorem Sensor.assemblyStep [PackingPrinciple] [ComplexityTheorem]
    [BlockTheorem] [SlotTheorem] [Stretch] : Sensor := by
  intro T F _ _ _ _ _ C ρ _ s f H hs _ hH₂
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨B,hB⟩ := ComplexityTheorem.finite C
  obtain ⟨c,hc⟩ := Costs.exists_of_large (le_max_left 100 (max B (max H s)))
  obtain ⟨w⟩ := nonempty_kit (c:=c) (hB.mono (by omega))
  have slots : card (Fin s) ≤ c.B := by rw [Fintype.card_fin]; omega
  have hH : 1 ≤ (H:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hH' : (H:ℝ) ≤ c.B := Nat.cast_le.mpr (by omega)
  have one := c.half (M:=1) (t:=0) (t':=1/2) le_rfl le_rfl (by norm_num) (by norm_num) hH hH'
  filter_upwards [loadable w one.ge, Stretch.run C]
    with p hp stretch inst levels κ A hA g hg
  obtain ⟨M,d⟩ := (Set.finite_range fun r : Fin s => (copies p f r : ℝ)).bddAbove
  have hd (r : Fin s) : copies p f r ≤ max 1 M := le_max_of_le_right (d ⟨r,rfl⟩)
  have two := c.half (le_max_left 1 M) (t:=1/2) (by norm_num) le_rfl (by norm_num) hH hH'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (c.threshold (2 * c.B * max 1 M)))] with k hk
  rintro ⟨n,I,_,v,Λ,h,hn,cop,count,hv,good,w₀,d₀,W,_,⟨Y,L,fact⟩,votes⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨l,hl⟩ := levels n cop
  obtain ⟨b⟩ := BlockTheorem.supply l
  have str := stretch hA hg hl b
  rw [Fintype.card_prod (α:=T)] at count
  classical
  refine clash slots hH hH' one hp two hd hk str count hv good
    (L:=wider (Fin d₀) W) ⟨fromCols 0 Y, L, by rw [wider_fill_right]; exact fact⟩ ?_
  refine votes.mono le_rfl (fun _ ⟨fix,endVotes⟩ => ⟨fix,
    endVotes.mono le_rfl fun _ ⟨fix',term⟩ => ⟨wider_fixed fix' _, fun Z => ?_⟩⟩)
  rw [wider_fill]
  exact term _

end OAI.NumberTheory.Transcendence.MumfordTate.F
