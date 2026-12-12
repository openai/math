module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Closure
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic

/-!
# Pairing with spectators

Approximation using auxiliary registers extends a class of paired families.
Iterated dilution on fresh registers removes dependence on the auxiliary
state to any prescribed tolerance at fixed calibration and normalization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation Circuit CAT Calibration

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
variable {X Y Z U V : Rack}

namespace Act

abbrev id (f : SelectedScales p) (X : Rack) : Act f X X := fun _ _ _ => idG

abbrev par (d : Act f X U) (e : Act f Y V) : Act f (X.prod Y) (U.prod V) :=
  fun i s θ => d i s θ ⨷ e i s θ

abbrev seq (d : Act f X Y) (e : Act f Y Z) : Act f X Z :=
  fun i s θ => d i s θ ⨟ e i s θ

end Act

namespace Perm

abbrev refl (X : Rack) : Perm X X := fun _ _ => .refl _

abbrev symm (e : Perm X Y) : Perm Y X := fun n b => (e n b).symm

abbrev trans (e : Perm X Y) (d : Perm Y Z) : Perm X Z :=
  fun n b => (e n b).trans (d n b)

abbrev prod (e : Perm X Y) (d : Perm U V) : Perm (X.prod U) (Y.prod V) :=
  fun n b => (e n b).prodCongr (d n b)

abbrev assoc (X Y Z : Rack) : Perm ((X.prod Y).prod Z) (X.prod (Y.prod Z)) :=
  fun _ _ => .prodAssoc ..

abbrev swap (X Y : Rack) : Perm (X.prod Y) (Y.prod X) :=
  fun _ _ => .prodComm ..

lemma sized (e : Perm X Y) (h : p.Sized X) : p.Sized Y :=
  h.fits.congr (.of_forall fun n => .of_forall fun b =>
    congrArg Nat.cast (Fintype.card_congr (e n b)))

end Perm

namespace Binds

lemma id : Binds f w X (fun _ _ => 1) (.id f X) :=
  ⟨.one, .of_forall fun _ _ _ => .of_forall fun _ => (MatrixHeight.run_one ..).symm⟩

lemma par {g : Program X} {h : Program Y} {d : Act f X X} {e : Act f Y Y}
    (hg : Binds f w X g d) (hh : Binds f w Y h e) :
    Binds f w (X.prod Y) (fun n b => PolyGate.par (g n b) (h n b)) (d.par e) := by
  refine ⟨hg.1.par hh.1, ?_⟩
  filter_upwards [hg.2, hh.2] with i hi hj s θ
  filter_upwards [hi s θ, hj s θ] with b hb hc
  rw [hb, hc, PolyGate.par_val, MatrixHeight.run_kronecker]

lemma seq {g h : Program X} {d e : Act f X X}
    (hg : Binds f w X g d) (hh : Binds f w X h e) :
    Binds f w X (fun n b => h n b * g n b) (d.seq e) := by
  refine ⟨hh.1.mul hg.1, ?_⟩
  filter_upwards [hg.2, hh.2] with i hi hj s θ
  filter_upwards [hi s θ, hj s θ] with b hb hc
  rw [hb, hc, Units.val_mul, MatrixHeight.run_mul]

lemma reindex {g : Program X} {d : Act f X X}
    (hg : Binds f w X g d) (e : Perm X Y) :
    Binds f w Y (fun n b => PolyGate.reindex (e n b) (g n b))
      ((e.symm.act f).seq (d.seq (e.act f))) := by
  refine ⟨hg.1.reindex e, hg.2.mono fun i hi s θ => (hi s θ).mono fun b hb => ?_⟩
  rw [Act.seq, Act.seq, MatrixIso.mat_seq, MatrixIso.mat_seq, hb, Perm.act, Perm.act,
    MatrixIso.mat_perm, MatrixIso.mat_perm, PolyGate.reindex_val, MatrixHeight.run_submatrix]
  exact (Equiv.reindex_pmat (e (f.n i) b) (e (f.n i) b) _).symm

end Binds

namespace Family

lemma run_pack (x : Family f E X) (y : Family f E Y)
    (d : Act f X U) (e : Act f Y V) :
    (x.pack y).run (d.par e) = (x.run d).pack (y.run e) :=
  funext fun _ => funext fun _ => funext fun _ => run_par ..

lemma run_id (x : Family f E X) : x.run (.id f X) = x :=
  funext fun _ => funext fun _ => funext fun _ => Circuit.Wires.run_id _

lemma perm_refl (x : Family f E X) : x.perm (.refl _) = x := by
  funext i s θ
  exact (congrArg (fun g => Circuit.Wiring.run g (x i s θ))
    MatrixIso.perm_idG.symm).trans (Circuit.Wires.run_id _)

lemma perm_prod (x : Family f E X) (y : Family f E Y)
    (e : Perm X U) (d : Perm Y V) :
    (x.pack y).perm (e.prod d) = (x.perm e).pack (y.perm d) := by
  funext i s θ
  exact (congrArg (fun g => Circuit.Wiring.run g (x i s θ ⊠ y i s θ))
    (MatrixIso.perm_par (e (f.n i)) (d (f.n i))).symm).trans (run_par ..)

lemma perm_trans (x : Family f E X) (e : Perm X Y) (d : Perm Y Z) :
    x.perm (e.trans d) = (x.perm e).perm d := by
  funext i s θ
  exact (congrArg (fun g => Circuit.Wiring.run g (x i s θ))
    (MatrixIso.perm_seq (e (f.n i)) (d (f.n i))).symm).trans (run_seq ..)

lemma perm_assoc (x : Family f E X) (y : Family f E Y) (z : Family f E Z) :
    ((x.pack y).pack z).perm (.assoc X Y Z) = x.pack (y.pack z) :=
  funext fun _ => funext fun _ => funext fun _ => run_assoc ..

lemma perm_assoc_symm (x : Family f E X) (y : Family f E Y) (z : Family f E Z) :
    (x.pack (y.pack z)).perm (Perm.assoc X Y Z).symm = (x.pack y).pack z :=
  funext fun _ => funext fun _ => funext fun _ => run_inv_assoc ..

lemma perm_swap (x : Family f E X) (y : Family f E Y) :
    (x.pack y).perm (.swap _ _) = y.pack x :=
  funext fun _ => funext fun _ => funext fun _ => run_swap ..

lemma pack_cold :
    (cold f E X).pack (cold f E Y) = .cold f E (X.prod Y) :=
  funext fun _ => funext fun _ => funext fun _ => StateLimit.pack_cold ..

lemma chord_pack (x x' : Family f E X) (y y' : Family f E Y) (t) :
    (x.pack y).chord (x'.pack y') t = (x.chord x' t).pack (y.chord y' t) :=
  funext fun _ => funext fun _ => funext fun _ => Circuit.chord_pack ..

lemma chord_same (x : Family f E X) (t) : x.chord x t = x :=
  funext fun _ => funext fun _ => funext fun _ => CAT.chord_same ..

end Family

variable {ε δ : ℝ}

namespace Close

variable {x x' : Family f E X} {y y' : Family f E Y}

lemma pack_left (h : Close ε y y') (x : Family f E X) :
    Close ε (x.pack y) (x.pack y') :=
  ((Close.zero x).pack h).weaken (zero_add _).le

lemma fst (h : Close ε (x.pack y) (x'.pack y')) : Close ε x x' :=
  h.mono fun _ hi s θ => le_trans (le_of_sq_le_sq ?_ dist_nonneg) (hi s θ)
where finally
  rw [Family.pack, Family.pack, sq_pack]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma snd (h : Close ε (x.pack y) (x'.pack y')) : Close ε y y' :=
  h.mono fun _ hi s θ => le_trans (le_of_sq_le_sq ?_ dist_nonneg) (hi s θ)
where finally
  rw [Family.pack, Family.pack, sq_pack]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Close

namespace PairClass

/-- Closed ε-neighborhood of the class with an explicit witness. -/
def Thick (C : PairClass f w E) (ε : ℝ) {X : Rack} (x : Family f E X) : Prop :=
  ∃ y, C.admissiblePair X y ∧ Close ε x y

variable {C : PairClass f w E} {x x' : Family f E X} {y y' : Family f E Y}

namespace Thick

lemma zero (h : C.admissiblePair X x) : C.Thick 0 x := ⟨_, h, .zero _⟩

lemma weaken (h : C.Thick ε x) (le : ε ≤ δ) : C.Thick δ x :=
  let ⟨_, k, c⟩ := h
  ⟨_, k, c.weaken le⟩

lemma thick (h : C.Thick ε x) (hd : Close δ x' x) : C.Thick (δ + ε) x' :=
  let ⟨_, k, c⟩ := h
  ⟨_, k, hd.trans c⟩

lemma sized (h : C.Thick ε x) : p.Sized X := h.elim fun _ k => C.sized k.1

lemma bounded (h : C.Thick ε x) : ∃ b, Close b x (.cold f E X) :=
  let ⟨_, k, c⟩ := h
  let ⟨_, b⟩ := C.bounded k
  ⟨_, c.trans b⟩

lemma perm (h : C.Thick ε x) (e : Perm X Y) : C.Thick ε (x.perm e) :=
  let ⟨_, k, c⟩ := h
  ⟨_, C.perm e k, c.run _⟩

lemma run (h : C.Thick ε x) {d : Act f X X} (hd : Drives f w X d) :
    C.Thick ε (x.run d) :=
  let ⟨_, k, c⟩ := h
  ⟨_, C.run hd k, c.run _⟩

lemma pack (h : C.Thick ε x) (j : C.Thick δ y) : C.Thick (ε+δ) (x.pack y) :=
  let ⟨_, k, c⟩ := h
  let ⟨_, l, d⟩ := j
  ⟨_, C.pack k l, c.pack d⟩

lemma chord (h : C.Thick ε x) (j : C.Thick ε x') (t) : C.Thick ε (x.chord x' t) :=
  let ⟨_, k, c⟩ := h
  let ⟨_, l, d⟩ := j
  ⟨_, C.chord k l t, c.chord d t⟩

lemma pad (h : C.Thick ε x) (s : p.Sized Y) :
    C.Thick ε (x.pack (.cold f E Y)) :=
  (h.pack (.zero (C.cold s))).weaken (add_zero _).le

lemma assoc {z : Family f E Z} (h : C.Thick ε ((x.pack y).pack z)) :
    C.Thick ε (x.pack (y.pack z)) :=
  Family.perm_assoc .. ▸ h.perm (.assoc X Y Z)

lemma assoc' {z : Family f E Z} (h : C.Thick ε (x.pack (y.pack z))) :
    C.Thick ε ((x.pack y).pack z) :=
  Family.perm_assoc_symm .. ▸ h.perm (Perm.assoc X Y Z).symm

lemma tailSwap {z : Family f E Z} (h : C.Thick ε (x.pack (y.pack z))) :
    C.Thick ε (x.pack (z.pack y)) := by
  simpa only [Family.perm_prod, Family.perm_refl, Family.perm_swap] using
    h.perm (.prod (.refl X) (.swap Y Z))

lemma interlace {a : Family f E U} {b : Family f E V}
    (h : C.Thick ε ((x.pack a).pack (y.pack b))) :
    C.Thick ε ((x.pack y).pack (a.pack b)) := by
  -- x, (a, (y, b)) → x, ((y, b), a)
  have h := h.assoc.tailSwap
  have k : C.Thick ε (x.pack (y.pack (b.pack a))) := by
    simpa only [Family.perm_prod, Family.perm_refl, Family.perm_assoc] using
      h.perm (.prod (.refl X) (.assoc Y V U))
  exact k.assoc'.tailSwap

end Thick

/-- Paired to arbitrary precision with an extra cold rack. -/
def Pairs (C : PairClass f w E) (X : Rack) (x : Family f E X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Rack, C.Thick ε (x.pack (.cold f E U))

namespace Pairs

lemma both (h : C.Pairs X x) (k : C.Pairs Y y) (he : 0 < ε) :
    ∃ U, C.Thick ε (x.pack (.cold f E U)) ∧ C.Thick ε (y.pack (.cold f E U)) := by
  obtain ⟨A, ha⟩ := h ε he
  obtain ⟨B, hb⟩ := k ε he
  refine ⟨A.prod B, ?_⟩
  rw [← Family.pack_cold]
  exact ⟨(ha.pad hb.sized.snd).assoc, (hb.pad ha.sized.snd).assoc.tailSwap⟩

lemma of_admissiblePair (h : C.admissiblePair X x) : C.Pairs X x :=
  fun _ he => ⟨X, ((Thick.zero h).pad (C.sized h)).weaken he.le⟩

lemma sized (h : C.Pairs X x) : p.Sized X :=
  let ⟨_, k⟩ := h 1 zero_lt_one
  k.sized.fst

lemma bounded (h : C.Pairs X x) : ∃ b, Close b x (.cold f E X) := by
  obtain ⟨A, k⟩ := h 1 zero_lt_one
  obtain ⟨b, hb⟩ := k.bounded
  rw [← Family.pack_cold] at hb
  exact ⟨b, hb.fst⟩

lemma pack (h : C.Pairs X x) (k : C.Pairs Y y) :
    C.Pairs (X.prod Y) (x.pack y) := by
  intro ε he
  obtain ⟨A, ha⟩ := h _ (half_pos he)
  obtain ⟨B, hb⟩ := k _ (half_pos he)
  refine ⟨A.prod B, ?_⟩
  rw [← Family.pack_cold]
  exact (ha.pack hb).interlace.weaken (add_halves _).le

lemma perm (h : C.Pairs X x) (e : Perm X Y) : C.Pairs Y (x.perm e) := by
  intro ε he
  obtain ⟨A, ha⟩ := h ε he
  refine ⟨A, ?_⟩
  simpa only [Family.perm_prod, Family.perm_refl] using ha.perm (.prod e (.refl A))

lemma run (h : C.Pairs X x) {d : Act f X X} (hd : Drives f w X d) :
    C.Pairs X (x.run d) := by
  intro ε he
  obtain ⟨A, ha⟩ := h ε he
  obtain ⟨g, hg⟩ := hd
  have hm : Drives f w (X.prod A) (d.par (.id f A)) := ⟨_, hg.par .id⟩
  refine ⟨A, ?_⟩
  simpa only [Family.run_pack, Family.run_id] using ha.run hm

lemma chord (h : C.Pairs X x) (k : C.Pairs X x') (t) : C.Pairs X (x.chord x' t) := by
  intro ε he
  obtain ⟨A, ha, hb⟩ := h.both k he
  exact ⟨A, by simpa only [Family.chord_pack, Family.chord_same] using ha.chord hb t⟩

end Pairs

/-! ## Dilution -/

private lemma diluteDist {R : Type*} [GateSystem R] {S : R → Type*} [Wires S]
    [∀ A, MetricSpace (S A)] [∀ A, CAT.Space (S A)] [IsometricGates S] [Nice S]
    {A : R} (y o : S A) (m : unitInterval) (half : (m:ℝ) = 1/2) :
    dist (CAT.chord (y ⊠ o) (o ⊠ y) m) (o ⊠ o) ≤ 3/4 * dist y o := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Circuit.chord_pack, sq_pack, dist_chord_right, dist_chord_left, half, dist_comm o y]
  linarith [sq_nonneg (dist y o)]

private lemma dilute (h : C.Thick ε (x.pack y)) {b : ℝ}
    (hy : Close b y (.cold f E Y)) :
    ∃ u : Family f E (Y.prod Y), C.Thick ε (x.pack u) ∧ Close (3/4*b) u (.cold f E _) := by
  let m : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have h₀ := (h.pad h.sized.snd).assoc
  have h₁ := h₀.chord h₀.tailSwap m
  rw [Family.chord_pack, Family.chord_same] at h₁
  refine ⟨_, h₁, ?_⟩
  rw [← Family.pack_cold]
  exact hy.mono fun i hi s θ => (diluteDist (y i s θ) _ m rfl).trans
    (mul_le_mul_of_nonneg_left (hi s θ) (by norm_num))

open scoped Topology

lemma Thick.cool (h : C.Thick ε (x.pack y)) (hd : 0 < δ) :
    ∃ U : Rack, C.Thick (δ + ε) (x.pack (.cold f E U)) := by
  obtain ⟨b, hb⟩ := h.bounded
  rw [← Family.pack_cold] at hb
  have iter (n : ℕ) : ∃ (Z : Rack) (z : Family f E Z),
      C.Thick ε (x.pack z) ∧ Close ((3/4)^n * b) z (.cold f E Z) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact ⟨Y, y, h, hb.snd⟩
    | succ n ih =>
      obtain ⟨Z, z, hz, cz⟩ := ih
      rw [pow_succ', mul_assoc]
      exact ⟨Z.prod Z, dilute hz cz⟩
  have lim : Tendsto (fun n : ℕ => (3/4)^n * b) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const b
  obtain ⟨n, hn⟩ := (lim.eventually (ge_mem_nhds hd)).exists
  obtain ⟨Z, z, hz, cz⟩ := iter n
  exact ⟨Z, hz.thick ((cz.weaken hn).symm.pack_left x)⟩

theorem excise {x : Family f E X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Y : Rack) (y : Family f E Y) (z : Family f E (X.prod Y)),
      C.Pairs (X.prod Y) z ∧ Close ε (x.pack y) z) :
    C.Pairs X x := by
  intro ε he
  have ht : 0 < ε/3 := by positivity
  obtain ⟨Y, y, z, hz, c⟩ := h _ ht
  obtain ⟨Z, k⟩ := hz _ ht
  obtain ⟨U, a⟩ := (k.thick (c.pack_right _)).assoc.cool ht
  exact ⟨U, a.weaken (by linarith)⟩

lemma fromShearMidpoint {x : Family f E X} {y : Family f E Y}
    {a b : Family f E (X.prod Y)} (ha : C.Pairs (X.prod Y) a) (hb : C.Pairs (X.prod Y) b)
    (t : unitInterval)
    (h : ∀ᶠ i in f.V, ∀ s θ, CAT.chord (a i s θ) (b i s θ) t = x i s θ ⊠ y i s θ) :
    C.Pairs X x :=
  excise fun _ e => ⟨Y, y, _, ha.chord hb t,
    h.mono fun _ i s θ => le_trans (dist_eq_zero.mpr (i s θ).symm).le e.le⟩

/-- Remaining condition: pairing GHZ families. -/
def PairsDyadic (C : PairClass f w E) : Prop :=
  ∀ {X}, p.Sized X → (∀ᶠ n in p.U, (X n).Dyadic) → ∀ a b : ℕ → ℝ,
    (∃ D, ∀ᶠ n in p.U, a n ≤ b n ∧ (X.post p n).rate * ((a n)^2 + (b n)^2) ≤ D) →
    C.Pairs X (.ghz f E X a b)

def closePairs (C : PairClass f w E) (pairsDyadic : PairsDyadic C) : ClosedPairs f w E where
  admissiblePair := C.Pairs
  sized := Pairs.sized
  bounded := Pairs.bounded
  cold h := Pairs.of_admissiblePair (C.cold h)
  pack := Pairs.pack
  perm e _ h := h.perm e
  run d h := h.run d
  chord := Pairs.chord
  ghz := pairsDyadic
  excise := excise

end PairClass
