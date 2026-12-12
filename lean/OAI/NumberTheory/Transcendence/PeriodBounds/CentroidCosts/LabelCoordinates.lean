module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.BottomRays
import OAI.NumberTheory.Transcendence.Schanuel.Compression.BlockCode
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Coordinates on label pages

Complement comparison akin to PeriodBounds.Entropy.Sampling heat_change. Use page
zip/map circuits (see also PeriodBounds.MetricCompletion.LookupBound and earlier Schanuel.Broadcast).
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT GateCosts
open scoped NNReal

variable [OperatorBounds] [Stabilize.{1,1}] [Digit]
    (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ)

local notation "P" X:max => Dome F.C F.Bin (F.page n X)
variable {X X' Y Y' L : Type} [Finite X] [Nonempty X] [Finite X'] [Nonempty X']
  [Finite Y] [Nonempty Y] [Finite Y'] [Nonempty Y'] [Finite L] [Nonempty L]

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
lemma display_swap (d : X × Y ≃ L) (x : P X) (y : P Y) :
    F.display n d x y = F.display n ((Equiv.prodComm ..).trans d) y x := by
  unfold display
  -- structural
  state_circuit
  hatch!
  intros; rfl

lemma display_congr (d : X × Y ≃ L) (d' : X' × Y' ≃ L)
    (e : X ≃ X') (h : ∀ v, (d'.symm v).1 = e (d.symm v).1)
    {a b c s : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ s) :
    F.display n d (F.flask n X a s) (F.flask n Y b c) =
      F.display n d' (F.flask n X' a s) (F.flask n Y' b c) := by
  obtain ⟨f,g,k⟩ := Compression.byKey_tail
    ((d.trans d'.symm).trans (e.symm.prodCongr (.refl _))) (by intro v; simp [h])
  have m (v) : d v = d' ((e.prodCongr g) (byKey f v)) := by
    simpa [Prod.map] using congrArg (fun u => d' ((e.prodCongr (.refl _)) u)) (DFunLike.congr_fun k v)
  rw [← F.map_flask n e, ← F.map_flask n g]
  unfold display
  rw [← run_par]
  conv_rhs => rw [← F.key_flask n f ha hb hc]
  state_circuit
  hatch!
  intro i v
  funext j
  exact m _

lemma lowerRay_congr {D : ℝ} (hD : 0 ≤ D) (d : X × Y ≃ L) (d' : X' × Y' ≃ L)
    (e : Y ≃ Y') (h : ∀ v, (d'.symm v).2 = e (d.symm v).2) :
    F.lowerRay n hD d = F.lowerRay n hD d' := by
  apply Ray.ext
  intro t
  rw [lowerRay, lowerRay]
  change F.display n d _ _ = F.display n d' _ _
  rw [display_swap, display_swap _ _ d']
  exact F.display_congr _ _ _ e h (by linarith [t.coe_nonneg]) (by linarith) le_rfl

variable {A Q : Type} [Finite A] [Finite Q] [Nonempty Q]

lemma run_floorRay [Nonempty A] {D : ℝ} (hD : 0 ≤ D)
    (τ : Equiv.Perm (X × A × Q))
    (d : X' × Y ≃ X × A × A) (d' : X' × Y ≃ X × A × A)
    (h : ∀ v q,
      (layout Q) (d' v,q) = τ.prodCongr (.refl A) (layout Q (d v,q)))
    (t : ℝ≥0) :
    run (F.mapG n τ ⨷ idG) ((F.floorRay n X A Q hD d) t) = (F.floorRay n X A Q hD d') t := by
  change run _ (F.backdrop _ _ (F.display ..)) = F.backdrop _ _ (F.display ..)
  unfold backdrop display
  state_circuit
  hatch!
  intro i v
  apply Prod.ext <;> funext j
  · exact congrArg Prod.fst (h _ _).symm
  · have g := congrArg Prod.snd (h (v.1.1 j,v.1.2 j) (v.2 j)).symm
    exact g

lemma bottom_transport [AddCommGroup A] {D : ℝ} (hD : 0 ≤ D)
    (τ : Equiv.Perm (X × A × Q)) (u : Equiv.Perm X) (f : X → A) (M : A ≃+ A)
    (hτ : ∀ x a q, τ (x,a,q) = (u x, f x + M a, q)) :
    (F.bottomRay n X A Q hD 0 (.refl A)).map
      (isometry_run (F.mapG n τ ⨷ idG)) =
    F.bottomRay n X A Q hD (fun x => -f (u.symm x)) M.toEquiv := by
  let d := masked (fun x => -f (u.symm x)) M.toEquiv
  let e := (u.prodCongr (.refl A)).prodCongr M.toEquiv
  unfold bottomRay
  apply Eq.trans (b := F.floorRay n X A Q hD (e.trans d))
  · apply Ray.ext; intro t
    apply F.run_floorRay
    rintro ⟨⟨x,b⟩,a⟩ q
    simp [d, e, layout, masked, hτ, add_comm]
  · unfold floorRay
    rw [F.lowerRay_congr _ _ _ d M.toEquiv]
    · intro v; simp [e]

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

/-! ## At a tap

Diagonal phases are free (use a dummy wire); apply after a wing.
Compare Schanuel.ComplexGL.Fourier for the elementary character identity
(algebraic property, not an algorithm). -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Circuit Matrix
open scoped Kronecker

lemma Table.key_wing {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [a : AddCommGroup Y] (F : Table a) (t : X → Y) :
    (byKey fun x => Equiv.addRight (t x)).pmat ℂ *
        ((1 : Matrix X X ℂ) ⊗ₖ F.wing) =
    ((1 : Matrix X X ℂ) ⊗ₖ F.wing) *
      diagonal (fun v => F.χ v.2 (-t v.1)) := by
  rw [Equiv.pmat_mul]
  ext ⟨x,y⟩ ⟨x',k⟩
  simp only [submatrix_apply, byKey_symm_apply, id_eq, mul_diagonal,
    kroneckerMap_apply, Matrix.one_apply]
  split
  · subst x'
    simp [Table.wing_apply]
    rw [AddChar.map_add_eq_mul]
    ring
  · simp

variable {ι : Type} [OperatorBounds] {C : PriceSystem ι} (L : FlagTemplateLaws C) {X Y : Safe C.mood}
include L

lemma FlagTemplateLaws.diag_tap (g : X ⇝ X) (hf : ∀ i, C.fire.On (g.mat i) 1)
    (hb : ∀ i, C.fire.On (g.back i) 1)
    (hz : ∀ i p q, p ≠ q → g.mat i p q = 0)
    {t : ℝ} {x : Hall C X} (hx : TapProd C t X x) :
    run g x = x := by
  rw [← dist_eq_zero, ← dist_pack_right _ _ (C.ghz unitR t t)]
  have e : run (g ⨷ idG) (x ⊠ C.ghz unitR t t) = _ :=
    L.tap_ctrl hx (L.val_wire Safe.warm_unit _) _
      (.of_on (.of_forall fun i => by simpa using (hf i).kronecker .one))
      (.of_on (.of_forall fun i => by simpa using (hb i).kronecker .one))
      (fun i p q h => by rw [AdmissibleGate.mat_par, kroneckerMap_apply, hz _ _ _ h, zero_mul])
  rw [run_par, run_id] at e
  exact dist_eq_zero.mpr e

lemma FlagTemplateLaws.translate_reversed (hY : Y.Warm) [∀ i, AddCommGroup (Y i)]
    (k : ∀ i, X i → Y i)
    {b s t : ℝ} (ht : s ≤ t) (hb : t ≤ b)
    {x : Hall C X} (hx : TapProd C t X x) :
    run (AdmissibleGate.perm fun i => byKey fun p => Equiv.addRight (k i p))
        (x ⊠ C.flag Y (fun _ => inferInstance) b s) =
      x ⊠ C.flag Y (fun _ => inferInstance) b s := by
  let F (i) := Table.any (inferInstance : AddCommGroup (Y i))
  let g : X ◇ Y ⇝ X ◇ Y := AdmissibleGate.perm fun i => byKey fun p => Equiv.addRight (k i p)
  let w : X ◇ Y ⇝ X ◇ Y := idG ⨷ wing Y L.armed hY F
  change run g _ = _
  rw [show x ⊠ C.flag Y _ b s = run w (x ⊠ C.ghz Y s b) by
    rw [run_par, run_id, L.wing_ghz hY F (ht.trans hb)]]
  have wf (i) : C.fire.On (w.mat i) 1 := by
    simpa only [one_mul] using! ValuationType.On.one.kronecker ((F i).on_wing (hY.allows i))
  have wb (i) : C.fire.On (w.back i) 1 := by
    simpa only [one_mul] using! ValuationType.On.one.kronecker ((F i).dual.on_wing (hY.allows i))
  apply (isometry_run (invG w)).injective
  rw [run_inv, ← run_seq, ← run_seq]
  apply L.diag_tap _ ?_ ?_ ?_ (hx.pack (.ghz hY ht hb))
  · intro i
    have hf : C.fire.On (g.mat i) 1 := ValuationType.On.perm _
    simpa only [one_mul] using! ((wb i).mul hf).mul (wf i)
  · intro i
    have hf : C.fire.On (g.back i) 1 := ValuationType.On.perm _
    simpa only [one_mul] using! (wb i).mul (hf.mul (wf i))
  · intro i p q hp
    have e : g.mat i * w.mat i = w.mat i * diagonal (fun v => (F i).χ v.2 (-k i v.1)) :=
      (F i).key_wing (k i)
    rw [AdmissibleGate.mat_seq, AdmissibleGate.mat_seq, AdmissibleGate.mat_invG, Matrix.mul_assoc, e,
      ← Matrix.mul_assoc, AdmissibleGate.backward, Matrix.one_mul, diagonal_apply_ne _ hp]

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT GateCosts
open scoped NNReal

variable [OperatorBounds] [Stabilize.{1,1}] [Digit]
    (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ)

local notation "P" X:max => Dome F.C F.Bin (F.page n X)
variable {X A L : Type} [Finite X] [Nonempty X] [Finite A] [AddCommGroup A] [Finite L] [Nonempty L]

variable (A) in
private def signed (b t : ℝ) : P A :=
  Dome.flag _ _ _ (fun i => inferInstanceAs (AddCommGroup (Fin (pageLen F.B n i) → A))) (F.k*b) (F.k*t)

private lemma signed_eq {b t : ℝ} (h : b ≤ t) :
    F.signed n A b t = F.flask n A b t := by
  apply CoreState.val_injective
  rw [signed, flask, Dome.val_flag, Dome.val_ghz, PriceSystem.flag_of_le _ _ _ (F.k_mono h)]

private lemma dist_signed (b t b' t' : ℝ) :
    dist (F.signed n A b t) (F.signed n A b' t') ^ 2 =
      F.unit n ^ 2 * (((b-b')^2 + (t-t')^2) * width A) := by
  rw [signed, signed, ← CoreState.dist_val, Dome.val_flag, Dome.val_flag, AuxiliaryCompletion.dist_put,
    F.C.jarLeague.dist_flag_sq (F.warm_page n _), F.rate_page, F.unit_sq]
  ring

private lemma key_signed (k : X → A) {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    run (F.keyG n (fun x => Equiv.addRight (k x)))
        (F.flask n X a t ⊠ F.signed n A b t) =
      F.flask n X a t ⊠ F.signed n A b t := by
  apply CoreState.val_injective
  rw [CoreState.val_run, CoreState.val_pack, signed, flask, Dome.val_flag,
    Dome.val_ghz, ← AuxiliaryCompletion.put_pack, ← AuxiliaryCompletion.put_run]
  apply congrArg
  let ag (i) : AddCommGroup (F.page n A i) :=
    inferInstanceAs (AddCommGroup (Fin (pageLen F.B n i) → A))
  exact F.C.jarLeague.translate_reversed (X := F.page n X) (F.warm_page n A) (fun i x j => k (x j)) le_rfl
    (F.k_mono hb) (.ghz (F.warm_page n X) (F.k_mono ha) le_rfl)

private def lowerLine (D : ℝ) (d : X × A ≃ L) : Line (P L) where
  path t := F.display n d (F.flask n X (-D) 1) (F.signed n A (-D-t) 1)
  speed := F.unit n * √(width A)
  dist_eq s t := by
    rw [display, display, dist_run, dist_run, dist_pack_left]
    refine (sq_eq_sq₀ dist_nonneg (by have := F.unit_pos n; positivity)).mp ?_
    rw [F.dist_signed, mul_pow, mul_pow, Real.sq_sqrt (width_nonneg _), Real.dist_eq, sq_abs]
    ring

private lemma lowerLine_pos {D : ℝ} (hD : 0 ≤ D) (d : X × A ≃ L) :
    (F.lowerLine n D d).pos = F.lowerRay n hD d := by
  apply Ray.ext
  intro t
  change F.display n d _ (F.signed ..) = F.display n d _ _
  rw [signed_eq _ _ (by linarith [t.coe_nonneg])]

private lemma lowerLine_tail {D : ℝ} (hD : 0 ≤ D) (d d' : X × A ≃ L)
    (k : X → A) (h : ∀ x a, d (x,a) = d' (x,a + k x))
    (t : ℝ) (ht : t ≤ -(D+1)) :
    F.lowerLine n D d t = F.lowerLine n D d' t := by
  change F.display n d _ _ = F.display n d' _ _
  unfold display
  conv_rhs => rw [← F.key_signed n k (by linarith) (by linarith)]
  state_circuit
  hatch!
  intro i v
  funext j
  exact h _ _

variable {D : ℝ} (s : X → A)

private def own : ((X × A) × A) ≃ (X × A × A) where
  toFun v := (v.1.1, v.2 - s v.1.1, v.1.2)
  invFun v := ((v.1, v.2.2), v.2.1 + s v.1)
  left_inv _ := by simp
  right_inv _ := by simp

private def stage (D : ℝ) (s : X → A) (t : ℝ) : P (X × A × A) :=
  F.display n (own s) (F.flask n (X × A) (-D) 0) (F.flask n A t 1)

variable (Q : Type) [Finite Q] [Nonempty Q]

private lemma stage_backdrop (t : ℝ) :
    F.backdrop n Q (F.stage n D s t) =
      F.display n (offset Q s)
          (F.flask n X (-D) 0)
          (run (F.zipG n _ _) (F.flask n A t 1 ⊠ F.flask n Q 1 1))
        ⊠ F.blank n A D := by
  unfold backdrop stage blank display
  rw [← F.zip_flask]
  state_circuit
  hatch!
  intros; rfl

private lemma stage_quantum :
    F.backdrop n Q (F.stage n D s 1) =
      loopKnot F n Q D s ⊠ F.blank n A D := by
  rw [stage_backdrop, F.zip_flask]
  rfl

lemma quantum_range :
    loopKnot F n Q D s ⊠ F.blank n A D ∈ Set.range (F.backdrop n Q) :=
  ⟨_, F.stage_quantum ..⟩

private lemma stage_classic :
    F.backdrop n Q (F.stage n D s (-D)) =
      F.classic n Q D s ⊠ F.blank n A D :=
  F.stage_backdrop _ _ _ _

variable (α : X → A) (U : Equiv.Perm A)

private def second : ((X × A) × A) ≃ (X × A × A) where
  toFun v :=
    let a := v.2 - s v.1.1
    (v.1.1, a, U.symm (a + α v.1.1 - v.1.2))
  invFun v := ((v.1, v.2.1 + α v.1 - U v.2.2), v.2.1 + s v.1)
  left_inv _ := by simp
  right_inv _ := by simp

private def switch : Equiv.Perm ((X × A) × A) where
  toFun v := ((v.1.1,v.2),v.1.2)
  invFun v := ((v.1.1,v.2),v.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma stage_other (hD : 0 ≤ D) :
    F.stage n D s (-D) =
      F.display n (switch.trans (second s α U))
        (run (F.zipG n _ _) (F.flask n X (-D) 0 ⊠ F.flask n A (-D) 1))
        (F.flask n A (-D) 0) := by
  have h : F.stage n D s (-D) =
      F.display n (second s α U) (F.flask n (X × A) (-D) 0) (F.flask n A (-D) 1) := by
    rw [stage, display_swap, display_swap _ _ (second ..)]
    refine F.display_congr _ _ _ (.refl _) ?_ le_rfl (by linarith) zero_le_one
    exact fun _ => rfl
  rw [h, ← F.zip_flask]
  unfold display
  show _ = _
  state_circuit
  hatch!
  intros; rfl

open Filter

-- As in PeriodBounds.HodgeBounds.AnnularComparison Focus bus formula.
omit [OperatorBounds] [Stabilize] [Digit] in
private lemma bus_of_offset {S : Type*} [MetricSpace S]
    (r : Ray S) (x : S) (a : ℝ≥0) (c : ℝ)
    (h : ∀ᶠ t in atTop, dist x (r t)^2 = dist (r a) (r t)^2 + c) :
    r.bus x = -(a:ℝ) * r.speed ^ 2 := by
  have hl : Tendsto (fun s : ℝ≥0 => 2 * (s : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (by norm_num)
  have u := (r.tendsto_sq (r a)).add ((tendsto_const_nhds (x := c)).div_atTop hl)
  rw [add_zero, r.bus_ray] at u
  refine tendsto_nhds_unique (r.tendsto_sq _) (u.congr' ?_)
  exact h.mono fun t ht => by dsimp; rw [ht]; ring

private lemma carry (hD : 0 ≤ D) :
    (F.lowerLine n D (masked α U)).neg.bus (F.stage n D s 1) =
    -(1+D) * (F.lowerLine n D (masked α U)).neg.speed ^ 2 := by
  refine bus_of_offset _ _ ⟨1+D,by linarith⟩
    (dist (F.flask n (X × A) (-D) 0) (F.flask n (X × A) (-D) 1) ^ 2) ?_
  have k (t : ℝ≥0) (ht : 1+D ≤ t) :
      (F.lowerLine n D (masked α U)).neg t =
        F.lowerLine n D (own s) (-(t:ℝ)) := by
    refine F.lowerLine_tail n hD _ _ (fun p => U p.2 - α p.1 + s p.1) ?_ _ (by linarith)
    intro p a
    simp [masked, own, ← add_assoc, ← add_sub_assoc]
  filter_upwards [eventually_ge_atTop (⟨1+D,by linarith⟩ : ℝ≥0)] with t ht
  rw [k t ht, k ⟨1+D, by linarith⟩ le_rfl]
  simp only [stage, lowerLine, display, dist_run, sq_pack, dist_self]
  change _ = (0:ℝ)^2 + dist (F.signed n A (-D - -(1+D)) 1) _ ^ 2 + _
  rw [show -D - -(1+D) = 1 from by ring, F.signed_eq n le_rfl]
  ring

private lemma land (hD : 0 ≤ D) :
    (F.lowerLine n D (masked α U)).pos.bus (F.stage n D s (-D)) = 0 := by
  have h₁ : -D ≤ 1 := by linarith
  let z := run (F.zipG n X A) (F.flask n X (-D) 0 ⊠ F.flask n A (-D) 1)
  rw [F.lowerLine_pos n hD, F.lowerRay_congr _ _ _ (switch.trans (second s α U)) (.refl _)
    (fun _ => rfl), F.stage_other n s α U hD, bus_of_offset _ _ 0
      (dist z (F.flask n (X × A) (-D) 1)^2 + F.unit n ^ 2 * width A)]
  · simp
  · refine .of_forall fun t => ?_
    simp only [lowerRay, display, dist_run, sq_pack, dist_self, NNReal.coe_zero, sub_zero]
    have h : -D - (t:ℝ) ≤ 1 := by linarith [t.coe_nonneg]
    rw [F.dist_flask_sq _ _ (show -D ≤ 0 from by linarith) h, F.dist_flask_sq _ _ h₁ h]
    dsimp [z]
    ring

lemma mask_line (α : X → A) (U : Equiv.Perm A) (hD : 0 ≤ D) :
    ∃ l, Line.pos l = F.bottomRay n X A Q hD α U ∧
      ∀ s : X → A,
      let x := loopKnot F n Q D s ⊠ F.blank n A D
      let y := F.classic n Q D s ⊠ F.blank n A D
      l.neg.bus x = -(1+D) * l.speed ^ 2 ∧ l.pos.bus y = 0 ∧
      dist x y = (1+D) * l.speed := by
  let l := F.lowerLine n D (masked α U)
  have f := F.isometry_backdrop n X A Q
  refine ⟨l.map f, ?_, fun s => ?_⟩
  · unfold bottomRay floorRay
    rw [← F.lowerLine_pos]
    rfl
  dsimp only
  rw [← F.stage_quantum, ← F.stage_classic]
  refine ⟨(l.neg.bus_map f _).trans (F.carry _ _ _ _ hD),
    (l.pos.bus_map f _).trans (F.land _ _ _ _ hD), ?_⟩
  rw [f.dist_eq, stage, stage, display, display, dist_run, dist_run, dist_pack_left]
  change _ = (1+D) * (F.unit n * √(width A))
  refine (sq_eq_sq₀ dist_nonneg (by have := F.unit_pos n; positivity)).mp ?_
  rw [F.dist_flask_sq _ _ le_rfl (by linarith), mul_pow, mul_pow, Real.sq_sqrt (width_nonneg _)]
  ring

lemma backdrop_absorb
    (d : ((X × A) × A) ≃ (X × A × A)) (π : Equiv.Perm (X × A))
    (hd : ∀ x a b, d.symm (x,a,b) = (π (x,b), a + s x)) :
    F.backdrop n Q (F.display n d (F.flask n (X × A) (-D) 0) (F.flask n A 1 1)) =
      loopKnot F n Q D s ⊠ F.blank n A D := by
  have e (v : X × A) (a : A) : d (π v,a) = own s (v,a) := by
    rw [← d.eq_symm_apply]
    change _ = d.symm (v.1, a - s v.1, v.2)
    rw [hd, sub_add_cancel, Prod.eta]
  rw [← F.stage_quantum, stage]
  apply congrArg
  conv_lhs => rw [← F.map_flask n π]
  unfold display
  state_circuit
  hatch!
  intro i v
  funext j
  exact e _ _

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
