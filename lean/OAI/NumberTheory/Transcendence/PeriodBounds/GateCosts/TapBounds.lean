module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.RankPerturbation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TapPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PriceLifting
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import all OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ControlledPrices


/-!
# Prices from a tap

With errors in decoding a label from tapped factors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology

section

variable {ι : Type} {b : ChargeScale ι} {X Y : Safe b.arch}
  {Z P : ι → Type} {f g : ∀ i, X i → Z i}

lemma Agree.refl (f : ∀ i, X i → Z i) : Agree f f := by simp [Agree]

lemma Agree.mono (h : Agree f g) {F G : ∀ i, X i → P i}
    (t : ∀ i x, f i x = g i x → F i x = G i x) : Agree F G := by
  refine squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (X.dim_pos i).le)
    (fun i => div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (X.dim_pos i).le) h
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val, mt (t i _) x.property⟩)
    (fun _ _ e => Subtype.ext (by have p := congrArg Subtype.val e; exact p))

lemma Agree.perm (h : Agree f g) (e : ∀ i, Y i ≃ X i) :
    Agree (fun i y => f i (e i y)) (fun i y => g i (e i y)) := by
  refine Tendsto.congr (fun i => ?_) h
  rw [Frame.dim,Frame.dim,Fintype.card_congr (e i)]
  congr 2
  exact (Nat.card_congr ((e i).subtypeEquiv (fun _ => Iff.rfl))).symm

lemma Agree.fst (h : Agree f g) :
    Agree (X := X ◇ Y) (fun i v => f i v.1) (fun i v => g i v.1) := by
  refine Tendsto.congr (fun i => ?_) h
  have d : (X ◇ Y).dim i = X.dim i * Y.dim i := Frame.dim_prod X.toFrame Y.toFrame _
  rw [d,Nat.card_congr
    (Equiv.prodSubtypeFstEquivSubtypeProd (β := Y i) (p := fun x => f i x ≠ g i x)), Nat.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card (α := Y i)]
  exact (mul_div_mul_right _ _ (Y.dim_pos i).ne').symm

lemma Agree.snd (h : Agree f g) :
    Agree (X := Y ◇ X) (fun i v => f i v.2) (fun i v => g i v.2) :=
  (h.fst (Y := Y)).perm (Y := Y ◇ X) fun _ => Equiv.prodComm ..

private lemma rank_bound (i) (A : Matrix (X i) (X i) ℂ)
    (h : ∀ x, f i x = g i x → ∀ y, A x y = 0) :
    A.rank ≤ Nat.card {x // f i x ≠ g i x} := by
  classical
  let w (x : X i) : ℂ := if f i x = g i x then 0 else 1
  have k : Matrix.diagonal w * A = A := by
    ext x y
    by_cases t : f i x = g i x <;> simp [w,t,h]
  rw [← k]
  refine (Matrix.rank_mul_le_left ..).trans ?_
  simp [Matrix.rank_diagonal,w,Nat.card_eq_fintype_card]

lemma Agree.rank (h : Agree f g) (A : ∀ i, Matrix (X i) (X i) ℂ)
    (t : ∀ i x, f i x = g i x → ∀ y, A i x y = 0) :
    Tendsto (fun i => ((A i).rank : ℝ) / X.dim i) b.U (𝓝 0) :=
  squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (X.dim_pos i).le)
    (fun i => div_le_div_of_nonneg_right (Nat.cast_le.mpr (rank_bound i _ (t i)))
      (X.dim_pos i).le) h

end

variable [InterpolationSystem] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {X Y A B : Safe F.b.arch} {Z G : F.ι → Type} {l u : ℝ}

local notation "Raw" => Dome F.C F.Bin

variable {x : Dome F.C F.Bin X} {y : Dome F.C F.Bin Y} {f : ∀ i, X i → Z i}

lemma Lit.mono {l' u' : ℝ} (p : Lit l u x) (h : l ≤ l') (k : u' ≤ u) : Lit l' u' x := by
  induction p with
  | bulb w b t => exact .bulb w (b.trans h) (k.trans t)
  | pack _ _ a b => exact .pack a b
  | perm e _ a => exact .perm e a

lemma Lit.warm (p : Lit l u x) : X.Warm := by
  induction p with
  | bulb w => exact w
  | pack _ _ a b => exact a.pair b
  | perm e _ a => exact a.equiv e

lemma DigitWindows.prod (p : DigitWindows l x) :
    ∃ a : CoreState (Hall F.C) X,
      PeriodBounds.FlagTests.TapProd F.C (F.k*l) X a.val ∧ Dome.put F.Bin a = x := by
  induction p with
  | bulb w b t =>
    exact ⟨Hall.tint .., .ghz w (F.k_mono b) (F.k_mono t), rfl⟩
  | pack _ _ a b =>
    obtain ⟨y,py,rfl⟩ := a
    obtain ⟨z,pz,rfl⟩ := b
    exact ⟨y ⊠ z, .pack py pz, Dome.put_pack ..⟩
  | perm e _ a =>
    obtain ⟨y,py,rfl⟩ := a
    exact ⟨run _ y, py.relabel e, Dome.put_run ..⟩

lemma DigitWindows.keys (p : DigitWindows l x) (w : Y.Warm) : ExactKeys (x ⊠ diagonalTap Y l) := by
  obtain ⟨y,h,rfl⟩ := p.prod
  exact dome_keys F.Bin h w

lemma DigitWindows.glaze (p : DigitWindows l x) : FilteredBounds x :=
  (p.keys Safe.warm_unit).glaze.left

lemma DigitWindows.shows (p : DigitWindows l x) (f : ∀ i, X i → Z i) : Shows l x f :=
  ⟨X, unitR, fun _ => Equiv.prodPUnit _, x, vac, p,trivial,(run_right x).symm,f,Agree.refl f⟩

lemma Reads.tap (p : Reads l u x f) (h : l ≤ u) : DigitWindows l x := by
  obtain ⟨_,_,_,_,_,a,b,rfl,_⟩ := p
  exact Lit.perm _ (.pack (a.mono le_rfl h) b)

lemma Reads.shows (p : Reads l u x f) (h : l ≤ u) : Shows u x f := by
  obtain ⟨_,_,_,_,_,a,_,rfl,k⟩ := p
  exact ⟨_,_,_,_,_,a.mono h le_rfl,trivial,rfl,k⟩

lemma Shows.map (p : Shows u x f) (d : ∀ i, Z i → G i) :
    Shows u x (fun i v => d i (f i v)) := by
  obtain ⟨_,_,_,_,_,a,b,rfl,c,h⟩ := p
  exact ⟨_,_,_,_,_,a,b,rfl,fun i v => d i (c i v),h.mono (fun _ _ => congrArg _)⟩

lemma DigitWindows.prepend {g : ∀ i, Y i → G i} (p : DigitWindows l x) (q : Shows l y g) :
    Shows l (x ⊠ y) (fun i v => (v.1,g i v.2)) := by
  obtain ⟨A,B,e,a,b,pa,_,rfl,d,h⟩ := q
  let z i := (Equiv.prodAssoc ..).trans ((Equiv.refl (X i)).prodCongr (e i))
  refine ⟨X ◇ A, B, z, x ⊠ a, b, .pack p pa, trivial, ?_,
    fun i v => (v.1,d i v.2), h.snd.mono (fun _ _ k => Prod.ext rfl k)⟩
  state_circuit
  hatch!
  intros; rfl

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
private lemma ExactKeys.wider
    (e : ∀ i, A i × B i ≃ X i) {a : Raw A} (b : Raw B)
    (p : ExactKeys (a ⊠ y))
    {g : ∀ i, A i → ComplexGL (Y i)} (u : ∀ i z, Uni (g i z)) :
    let z := run (AdmissibleGate.perm e) (a ⊠ b) ⊠ y
    run (glide (Tube.blocks (fun i v => g i ((e i).symm v).1))) z = z := by
  let d (i) : ((A ◇ Y) ◇ B) i ≃ (X ◇ Y) i :=
    { toFun v := (e i (v.1.1,v.2), v.1.2)
      invFun w := ((((e i).symm w.1).1,w.2), ((e i).symm w.1).2)
      left_inv v := by simp
      right_inv w := by simp }
  intro z
  have zz : z = run (AdmissibleGate.perm d) ((a ⊠ y) ⊠ b) := by
    unfold z; state_circuit; hatch!; intros; rfl
  have k := floats_uni (uni_blocks u)
  have ff : fare z (Tube.rewire d ((Tube.blocks g).par 1)) = 0 := by
    rw [zz,(k.par .one).fare_wire,fare_left k,fare_zero]
    exact p.free u
  rw [fare_zero] at ff
  convert! ff using 3
  ext i v w
  simp [Tube.blocks,Tube.rewire,Tube.par,block_apply,d,kron_apply,Matrix.one_apply]
  simp only [← (e i).symm.injective.eq_iff (a := v.1), Prod.ext_iff]
  by_cases h : ((e i).symm v.1).2 = ((e i).symm w.1).2 <;> simp only [h,and_true,and_false,↓reduceIte]

variable [PreservesMeans]

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
private lemma agree_guard {g h : ∀ i, X i → ComplexGL (Y i)} (a : Agree g h)
    (u : ∀ i v, Uni (g i v)) (v : ∀ i w, Uni (h i w)) (p : Raw (X ◇ Y)) :
    run (glide (Tube.blocks g)) p = run (glide (Tube.blocks h)) p := by
  refine PreservesMeans.sparse F.C F.Bin _ _ p ?_
  apply (a.fst (Y := Y)).rank (fun i => _ - _)
  intro i x k y
  rw [(floats_uni (uni_blocks u)).mat,(floats_uni (uni_blocks v)).mat,
    level_unitary (uni_blocks u i),level_unitary (uni_blocks v i),Matrix.sub_apply]
  simp [Tube.blocks,block_apply,k]

lemma Shows.guards (p : Shows u x f) (w : Y.Warm) : Guards (x ⊠ diagonalTap Y u) (Same f) := by
  intro g t uu
  obtain ⟨A,B,e,a,b,h,_,rfl,d,c⟩ := p
  let k i (v : A i) := g i (Function.invFun (f i) (d i v))
  refine Eq.trans (agree_guard ?_ uu (fun _ _ => uu ..) _) ((h.keys w).wider e b
    (g := k) (fun _ _ => uu ..))
  exact c.mono fun i x z => t _ _ _ (by
    change f i x = f i (Function.invFun (f i) (d i ((e i).symm x).1))
    rw [← z]; exact (Function.invFun_eq (Set.mem_range_self x)).symm)

lemma Shows.spout (p : Shows u x f) (w : Y.Warm) : MatchedTap x f (diagonalTap Y u) where
  guards := p.guards w
  matched _ t := (p.guards w).bill t
  colors _ _ _ t h := (p.guards w).mix t h.glaze _

lemma Shows.fixed (p : Shows u x f) {d} (t : Through (Same f) d)
    (h : ∀ i v, (d i v).re = 0) : run (glide (bend d)) x = x := by
  rw [← fare_zero, ← fare_left (floats_uni (uni_bend h)) _ (diagonalTap unitR u), ← bend_left, fare_zero]
  exact (p.guards Safe.warm_unit).diag
    (fun _ _ _ m => funext fun _ => t _ _ _ m) (fun _ _ => h ..)

lemma Shows.bill (p : Shows u x f) {d} (t : Through (Same f) d)
    (h : Light (bend d)) : fare x (bend d) ≤ peak (bend d) :=
  (Pigment.scalarMatch x d
    (p.fixed (fun _ _ _ m => by simp [Pigment.shade,t _ _ _ m]) (by simp [Pigment.shade]))
    (fun z hz => p.fixed (fun _ _ _ m => by simp [Pigment.realField,t _ _ _ m]) (by simp [hz]))).bill h

lemma Shows.fare (p : Shows u x f) (w : Y.Warm) {d : ∀ i, (X ◇ Y) i → ℂ}
    (t : ∀ i z v w, f i v = f i w → d i (v,z) = d i (w,z))
    (h : Light (bend d)) : fare (x ⊠ diagonalTap Y u) (bend d) ≤ peak (bend d) := by
  rw [bend_blocks] at h ⊢
  exact (p.guards w).bill
    (fun _ _ _ m => congrArg wave (funext fun _ => t _ _ _ _ m)) h

lemma taps : Taps X where
  quantum w t :=
    ⟨dome_haar F.Bin w _, fun _ => (dome_haar F.Bin w (F.k*t)).bill⟩
  common _ _ h := ⟨h.shows _, h.glaze, fun _ => h.glaze.bill⟩
  contexts _ _ _ _ h p := ⟨p.tap h,p.shows h⟩
  control _ _ _ p _ w := p.spout w
  diagonal _ _ _ p _ t := p.bill t
  pack_Q _ h k _ := Dome.pack_ghz F.C F.Bin h k _ _
  bend_diag _ _ := rfl
  blocks g := ⟨fun _ _ _ => block_apply ..,uni_blocks,by
    intro s i v w
    simp [tinted, Tube.blocks, block_apply]⟩
  logs g d h := by
    funext i
    apply Units.ext
    have k := Matrix.GeneralLinearGroup.det_ne_zero (g i)
    rw [h,Matrix.det_diagonal,Finset.prod_ne_zero_iff] at k
    exact (h i).trans (congrArg Matrix.diagonal
      (funext fun _ => (Complex.exp_log (k _ (Finset.mem_univ _))).symm))

/-! Expansion monotonicity: widening intervals can't increase fare. -/

omit [PreservesMeans]

open scoped unitInterval

/-- Through y, one can go as far beyond as desired from x while
retaining the common tap. -/
def Expands (l : ℝ) (x y : Raw X) : Prop :=
  ∀ t : I, 0 < (t : ℝ) → ∃ z : Raw X, DigitWindows l z ∧ y = chord x z t

lemma bulb_chord (hx : X.Warm) {a b c d : ℝ}
    (h : a ≤ b) (k : c ≤ d) (t : I) :
    chord (bulb X a b) (bulb X c d) t =
      bulb X ((1-t)*a + t*c) ((1-t)*b + t*d) := by
  have w := t.2.1
  have v := sub_nonneg.mpr t.2.2
  have m : (1-t)*a+t*c ≤ (1-t)*b+t*d := by gcongr
  apply Eq.symm; apply eq_chord <;>
    rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow] <;>
    unfold bulb <;>
    simp only [Dome.dist_ghz_sq F.C F.Bin hx (F.k_mono h) (F.k_mono k),
      Dome.dist_ghz_sq F.C F.Bin hx (F.k_mono m) (F.k_mono h),
      Dome.dist_ghz_sq F.C F.Bin hx (F.k_mono m) (F.k_mono k)] <;>
    exact le_of_eq (by ring)

lemma Expands.bulb (w : X.Warm) {a b c d : ℝ}
    (h : c ≤ a) (k : a ≤ l) (s : l ≤ b) (p : b ≤ d) :
    Expands l (bulb X a b) (bulb X c d) := by
  intro t ht
  let m := a + (c-a)/(t:ℝ)
  let n := b + (d-b)/(t:ℝ)
  have hm : m ≤ l := (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.le)).trans k
  have hn : l ≤ n := s.trans (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr p) ht.le))
  refine ⟨_, Lit.bulb w hm hn, ?_⟩
  rw [bulb_chord w (k.trans s) (hm.trans hn)]
  congr 1 <;> dsimp only [m,n] <;> field_simp <;> ring

lemma DigitWindows.refl (h : DigitWindows l x) : Expands l x x :=
  fun _ _ => ⟨x,h, by simp⟩

lemma Expands.pack {x' : Raw X} {y' : Raw Y} (h : Expands l x x') (k : Expands l y y') :
    Expands l (x ⊠ y) (x' ⊠ y') := by
  intro t ht
  obtain ⟨a,p,rfl⟩ := h t ht
  obtain ⟨b,q,rfl⟩ := k t ht
  exact ⟨_,Lit.pack p q,(chord_pack ..).symm⟩

lemma Expands.perm {x' : Raw X} (h : Expands l x x') (e : ∀ i, X i ≃ Y i) :
    Expands l (run (AdmissibleGate.perm e) x) (run (AdmissibleGate.perm e) x') := by
  intro t ht
  obtain ⟨a,p,rfl⟩ := h t ht
  exact ⟨_,Lit.perm e p,run_chord ..⟩

lemma Lit.expands (p : Lit l u x) (h : l ≤ u) : Expands l (GateCosts.bulb X l u) x := by
  induction p with
  | bulb w a b => exact .bulb w a le_rfl h b
  | pack a b f g =>
    rw [GateCosts.bulb, ← Dome.pack_ghz F.C F.Bin a.warm b.warm]
    exact f.pack g
  | perm e a f =>
    rw [GateCosts.bulb, ← Dome.run_ghz F.C F.Bin e a.warm]
    exact f.perm e

lemma Expands.antitone {x' : Raw X} (h : Expands l x x')
    (w : Y.Warm) (y : Raw Y)
    {d : ∀ i, (X ◇ Y) i → ℂ} (hd : Light (bend d)) :
    fare (x' ⊠ y) (bend d) ≤ fare (x ⊠ y) (bend d) := by
  let C := peak (bend d) + 2 * dist y (diagonalTap Y l)
  have k (z : Raw X) (p : DigitWindows l z) : fare (z ⊠ y) (bend d) ≤ C := by
    refine (fare_le _ (z ⊠ diagonalTap Y l) _).trans ?_
    rw [dist_pack_left]
    exact add_le_add_left ((p.keys w).glaze.bill hd) _
  have limit : Tendsto (fun t => (1-t) * fare (x ⊠ y) (bend d) + t*C) (𝓝[>] (0:ℝ))
      (𝓝 (fare (x ⊠ y) (bend d))) := by
    have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using ((t.const_sub 1).mul_const (fare (x ⊠ y) (bend d))).add (t.mul_const C)
  apply ge_of_tendsto limit
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  let s : I := ⟨t,ht.1.le,ht.2⟩
  obtain ⟨z,p,e⟩ := h s ht.1
  have eq : x' ⊠ y = chord (x ⊠ y) (z ⊠ y) s := by simp [e,chord_pack]
  rw [eq]
  exact (fare_chord ..).trans (add_le_add_right (mul_le_mul_of_nonneg_left (k z p) ht.1.le) _)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
