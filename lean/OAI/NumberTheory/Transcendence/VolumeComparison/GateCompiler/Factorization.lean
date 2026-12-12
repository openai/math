module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GateEvaluation
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireEvaluation
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Compilation
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Single-source factorization

A uniform compilation result for Seed into EvaluationDiagram:

* on an extended register, produce one baseline
  product of wires, on which the song achieves the seed exactly
  up to a spectator state;
* this spectator is balanced relative to the origin,
  with a cost bound and even an exact cost prescription;
* supports shared input for two seeds.

Not using cost or centering of gates at all. In particular
the spectator cost doesn't depend on the gates or realization
(except through the ultrafilter); we accomplish this even when
merging songs by segments, by moving the spectators apart on
distinct registers.

Averaging on fresh placements then gets spectator error down to
requested tolerance (dilution).

The `CommonInput` compiler theorem
was originally obtained here by invoking lattice compilation
after this dilution. Now subsumed by a stronger result with
more of the paper's intermediate objects pinned down
(`BlockFormula.feast`, also a different approach, reusing in particular
the lattice compilation); so for the joint library,
share that proof. The other major application,
to Anchor, now also uses BlockFormula. Keeping the song results
as a separate, archival approach (e.g. `reprise`),
not needed for the final results.
Like throughout the
project we defer assembly of proofs of building blocks (here
`OperatorBounds`).

Credits as in `Meter`, `Play`, `Station`. Cf.
`PeriodBounds.Tail.Pot` for padding with spectators through
product/segment/relabeling syntax (similar kind of induction);
we need the stronger result on single/shared sources and
support for through-index data/gates/parameters.
Cf. also `PeriodBounds.Current.Tray` for dilution.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit CAT PeriodBounds Filter
open scoped unitInterval

variable {ι : Type} {G : Reg ι → Type*}
  {X Y A B : Reg ι}

local infixr:35 "◇ₛ " => Reg.prod

/-- Adding a register (A, then the new B, auxiliary). -/
def Cable.pad (b : Cable (X ◇ₛ A)) (c : Cable B) : Cable (X ◇ₛ A ◇ₛ B) :=
  (b.tensor c).perm (fun _ => Equiv.prodAssoc ..)

def Cable.widen (b : Cable (X ◇ₛ A)) : Cable (X ◇ₛ A ◇ₛ A) :=
  b.pad (.O A)

namespace EvaluationDiagram

def pad (s : EvaluationDiagram G (X ◇ₛ A)) (B : Reg ι) : EvaluationDiagram G (X ◇ₛ A ◇ₛ B) :=
  (s.pair (stay B)).transport (fun _ => Equiv.prodAssoc ..)

def swapPadding (s : EvaluationDiagram G (X ◇ₛ A)) : EvaluationDiagram G (X ◇ₛ A ◇ₛ A) :=
  (s.pad A).act (.perm (fun _ => (.prodCongr (.refl _) (.prodComm ..))))

variable {s : EvaluationDiagram G (X ◇ₛ A)} {n : ℕ} {l : List (Σ X, G X)}

lemma depth_pad (B : Reg ι) : (s.pad B).depth = s.depth := by simp [pad]

lemma depth_swapPadding : s.swapPadding.depth = s.depth := by simp [swapPadding, depth_pad]

lemma Tab.pad (h : Tab n l s) (B : Reg ι) : Tab (n+2) l (s.pad B) :=
  (h.pair .stay).transport _

lemma Tab.swapPadding (h : Tab n l s) : Tab (n+3) l s.swapPadding :=
  (h.pad A).spin _

variable [OperatorBounds] {C : PriceSystem ι} {τ : Program C.mood G} {b : Cable (X ◇ₛ A)}
  {x : Hall C (X.safe C.mood)} {y : Hall C (A.safe C.mood)}

lemma play_pad (e : s.play C τ b = x ⊠ y) (c : Cable B) :
    (s.pad B).play C τ (b.pad c) = x ⊠ y ⊠ c.eval C := by
  rw [pad, Cable.pad, play_transport, play_pair, play_stay, e]
  exact run_assoc ..

lemma play_firstSlot (e : s.play C τ b = x ⊠ y) :
    (s.pad A).play C τ b.widen = x ⊠ y ⊠ hallO C _ := by
  rw [Cable.widen, play_pad e, Cable.eval]

lemma play_secondSlot (e : s.play C τ b = x ⊠ y) :
    s.swapPadding.play C τ b.widen = x ⊠ hallO C _ ⊠ y := by
  rw [swapPadding, play_act, play_firstSlot e, Script.play_perm]
  state_circuit
  hatch!
  intros; rfl

end EvaluationDiagram

namespace EvaluationScale

variable [OperatorBounds] {C : PriceSystem ι} {d : EvaluationScale ι}
variable {n m : ℕ} {x : Seed G X} {b : Cable (X ◇ₛ A)}

def larger (n : ℕ) := n+n+4

lemma Station.pad (h : d.Station n b) {c : Cable B} (k : d.Station m c) :
    d.Station (n+m+2) (b.pad c) :=
  (h.tensor k).perm _

lemma Station.widen (h : d.Station n b) :
    d.Station (larger n) b.widen :=
  (h.pad (.O h.stage.crew.snd)).mono (by unfold larger; omega)

/-- Semantic factorization by a song on a given baseline. -/
structure Sings (d : EvaluationScale ι) (n : ℕ) (ε : ℝ) (x : Seed G X)
    (b : Cable (X ◇ₛ A)) (s : EvaluationDiagram G (X ◇ₛ A)) : Prop where
  tab : s.Tab n x.gates
  cost : ∃ r : Ultrafilter ι → ℝ, ∀ C : PriceSystem ι, d.Trial C → ∀ τ : Program C.mood G,
    ∃ y : Hall C (A.safe C.mood), Meter y (r C.U) (ε * d.R) ∧
      s.play C τ b = x.eval C τ ⊠ y

variable {s : EvaluationDiagram G (X ◇ₛ A)} {ε ε' : ℝ}

lemma Sings.mono (h : d.Sings n ε x b s) (l : n ≤ m) (g : ε ≤ ε') :
    d.Sings m ε' x b s := by
  obtain ⟨r,hr⟩ := h.cost
  refine ⟨h.tab.mono l, r, fun C T τ => ?_⟩
  obtain ⟨y,p,e⟩ := hr C T τ
  exact ⟨y, p.mono (mul_le_mul_of_nonneg_right g d.hR.le), e⟩

/-- Dilution step. -/
lemma Sings.dilute (h : d.Sings n ε x b s) :
    ∃ t, d.Sings (larger n) (3/4 * ε) x b.widen t := by
  obtain ⟨r,hr⟩ := h.cost
  refine ⟨.seg (fun _ => halfTime) (s.pad A) s.swapPadding,
    (((h.tab.pad A).mono (Nat.le_succ _)).seg h.tab.swapPadding _).mono (by unfold larger; omega),
    (fun u => r u / 2), fun C T τ => ?_⟩
  obtain ⟨y,p,e⟩ := hr C T τ
  rw [mul_assoc]
  refine ⟨_, p.dilute, ?_⟩
  rw [EvaluationDiagram.play_seg, EvaluationDiagram.play_firstSlot e, EvaluationDiagram.play_secondSlot e, chord_pack', chord_same,
    tendsto_const_nhds.limUnder_eq]
  rfl

/-- A seed has a suitable factorization on this baseline;
and for a plain seed the song is just one terminal midpoint. -/
structure HasSeedFactorization (d : EvaluationScale ι) (n : ℕ) (x : Seed G X) (b : Cable (X ◇ₛ A)) : Prop where
  station : d.Station n b
  aux : DivPow A X
  has : ∃ s, d.Sings n n x b s ∧ (x.Plain → s.depth = 0)

lemma HasSeedFactorization.mono (h : d.HasSeedFactorization n x b) (l : n ≤ m) :
    d.HasSeedFactorization m x b :=
  let ⟨s,hs,p⟩ := h.has
  ⟨h.station.mono l, h.aux, s, hs.mono l (by exact_mod_cast l), p⟩

namespace HasSeedFactorization

lemma O (hw : d.crew n X) :
    d.HasSeedFactorization (n+n) (Seed.O (G := G) X) (.O (X ◇ₛ X)) := by
  refine ⟨.O (hw.pair hw), .refl _, EvaluationDiagram.stay _, ?_, fun _ => rfl⟩
  refine ⟨.mono .stay (Nat.zero_le _), fun _ => 0, fun C _ τ =>
    ⟨hallO C _, (Meter.base _).mono (mul_nonneg (Nat.cast_nonneg _) d.hR.le), ?_⟩⟩
  rw [EvaluationDiagram.play_stay, Cable.eval, Seed.eval, Hall.hallO_pair]

lemma gate (h : d.HasSeedFactorization n x b) {p : Script G X} (hp : p.depth ≤ n) :
    d.HasSeedFactorization (n+2) (x.gate p) b := by
  obtain ⟨s,⟨k,r,f⟩,p0⟩ := h.has
  have mn : n ≤ n+2 := by omega
  refine ⟨h.station.mono mn, h.aux, s.act (p.tensor (.ident _)),
    ⟨?_, r, fun C T τ => ?_⟩, fun q => by rw [EvaluationDiagram.depth_act]; exact p0 q⟩
  · rw [Seed.gates]
    exact ((k.weaken (List.subset_append_right p.gates _)).mono (Nat.le_succ _)).act
      (by simpa) (by simp)
  · obtain ⟨y,k,e⟩ := f C T τ
    refine ⟨y,k.mono (d.pay_mono mn), ?_⟩
    rw [EvaluationDiagram.play_act, e, Script.play_tensor, Script.play_ident, Seed.eval]
    rfl

lemma perm (h : d.HasSeedFactorization n x b) (π : ∀ i, X i ≃ Y i) :
    ∃ b' : Cable (Y ◇ₛ A), d.HasSeedFactorization (n+1) (x.perm π) b' := by
  obtain ⟨s,⟨k,r,f⟩,p0⟩ := h.has
  let e : ∀ i, (X ◇ₛ A) i ≃ (Y ◇ₛ A) i := fun i => (π i).prodCongr (.refl _)
  refine ⟨_, h.station.perm e, h.aux.trans (.equiv π),
    s.transport e, ⟨k.transport e, r, fun C T τ => ?_⟩,
    fun q => by rw [EvaluationDiagram.depth_transport]; exact p0 q⟩
  obtain ⟨y,k,g⟩ := f C T τ
  refine ⟨y,k.mono (d.pay_mono (Nat.le_succ _)), ?_⟩
  rw [EvaluationDiagram.play_transport, g, Seed.eval]
  state_circuit
  hatch!
  intros; rfl

omit [OperatorBounds] in
private lemma pay_add {l : ℕ} (d : EvaluationScale ι) (h : n+m ≤ l) :
    (n:ℝ)*d.R + m*d.R ≤ l*d.R := by
  rw [← add_mul, ← Nat.cast_add]
  exact d.pay_mono h

lemma tensor (h : d.HasSeedFactorization n x b)
    {z : Seed G Y} {c : Cable (Y ◇ₛ B)} (j : d.HasSeedFactorization m z c) :
    ∃ b' : Cable ((X ◇ₛ Y) ◇ₛ A ◇ₛ B),
      d.HasSeedFactorization (n+m+2) (x.tensor z) b' := by
  obtain ⟨s,⟨k,r,f⟩,p0⟩ := h.has
  obtain ⟨t,⟨l,u,g⟩,q0⟩ := j.has
  refine ⟨_, (h.station.tensor j.station).perm (fun _ => .prodProdProdComm ..),
    (h.aux.trans .fst).prod (j.aux.trans .snd),
    (s.pair t).transport (fun _ => .prodProdProdComm ..),
    ⟨?_, fun i => r i + u i, fun C T τ => ?_⟩, ?_⟩
  · rw [Seed.gates]
    exact ((k.weaken (List.subset_append_left _ _)).pair
      (l.weaken (List.subset_append_right _ _))).transport _
  · obtain ⟨y,k,e⟩ := f C T τ
    obtain ⟨w,l,a⟩ := g C T τ
    refine ⟨_, (k.pack l).mono (pay_add d (by omega)), ?_⟩
    rw [EvaluationDiagram.play_transport, EvaluationDiagram.play_pair, e, a, Seed.eval]
    state_circuit
    hatch!
    intros; rfl
  · rintro ⟨p,q⟩
    rw [EvaluationDiagram.depth_transport, EvaluationDiagram.depth_pair, p0 p, q0 q, add_zero]

/-- Synchronizing two factorizations by using both input registers. -/
lemma bridge (h : d.HasSeedFactorization n x b)
    {z : Seed G X} {c : Cable (X ◇ₛ B)} (j : d.HasSeedFactorization m z c) :
    d.HasSeedFactorization (n+m+3) x (b.pad c) ∧ d.HasSeedFactorization (n+m+3) z (b.pad c) := by
  have a := (h.station.pad j.station).mono (Nat.le_succ _)
  have v := h.aux.prod j.aux.join
  constructor
  · obtain ⟨s,⟨k,r,f⟩,p0⟩ := h.has
    obtain ⟨u,g⟩ := j.station.cost
    refine ⟨a, v, s.pad _, ⟨(k.pad _).mono (by omega),
      fun i => r i + u i, fun C T τ => ?_⟩, fun p => by rw [EvaluationDiagram.depth_pad, p0 p]⟩
    obtain ⟨y,k,e⟩ := f C T τ
    exact ⟨_, (k.pack (g C T)).mono (pay_add d (by omega)), EvaluationDiagram.play_pad e c⟩
  · obtain ⟨s,⟨k,r,f⟩,p0⟩ := j.has
    obtain ⟨u,g⟩ := h.station.cost
    -- Exchange the factors X between copies.
    let e : ∀ i, (X ◇ₛ A ◇ₛ X ◇ₛ B) i ≃ (X ◇ₛ A ◇ₛ X ◇ₛ B) i :=
      fun _ => ⟨fun (x,y,z,w) => (z,y,x,w), fun (x,y,z,w) => (z,y,x,w),
        fun _ => rfl, fun _ => rfl⟩
    let e' : ∀ i, ((X ◇ₛ A) ◇ₛ B) i ≃ (A ◇ₛ X ◇ₛ B) i :=
      fun _ => ⟨fun ((x,y),w) => (y,x,w), fun (y,x,w) => ((x,y),w),
        fun _ => rfl, fun _ => rfl⟩
    refine ⟨a, v, (((EvaluationDiagram.stay (X ◇ₛ A)).pair s).transport (fun _ => .prodAssoc ..)).act (.perm e),
      ⟨(((EvaluationDiagram.Tab.stay.pair k).transport _).spin e).mono (by omega),
        fun i => u i + r i, fun C T τ => ?_⟩,
      fun p => by simp [p0 p]⟩
    obtain ⟨y,k,r⟩ := f C T τ
    refine ⟨_, (((g C T).pack k).ride _ (AdmissibleGate.run_perm_hallO C e')).mono
      (pay_add d (by omega)), ?_⟩
    rw [EvaluationDiagram.play_act, Cable.pad, EvaluationDiagram.play_transport, EvaluationDiagram.play_pair,
      EvaluationDiagram.play_stay, r, Script.play_perm]
    state_circuit
    hatch!
    intros; rfl

lemma seg (h : d.HasSeedFactorization n x b) {z : Seed G X} (j : d.HasSeedFactorization n z b) (v : ι → I) :
    d.HasSeedFactorization (larger n) (x.seg v z) b.widen := by
  obtain ⟨s,⟨k,r,f⟩,_⟩ := h.has
  obtain ⟨t,⟨l,u,g⟩,_⟩ := j.has
  refine ⟨h.station.widen, h.aux.prod h.aux, .seg v (s.pad _) t.swapPadding, ⟨?_,
    (fun U =>
      (1 - ((limUnder U v : I):ℝ))^2 * r U +
      ((limUnder U v : I):ℝ)^2 * u U), fun C T τ => ?_⟩, by simp⟩
  · rw [Seed.gates]
    exact ((((k.weaken (List.subset_append_left _ _)).pad A).mono (Nat.le_succ _)).seg
      (l.swapPadding.weaken (List.subset_append_right _ _)) _).mono (by unfold larger; omega)
  obtain ⟨y,k,e⟩ := f C T τ
  obtain ⟨w,l,a⟩ := g C T τ
  refine ⟨_, (k.blend l _).mono (d.pay_mono (by unfold larger; omega)), ?_⟩
  rw [EvaluationDiagram.play_seg, EvaluationDiagram.play_firstSlot e, EvaluationDiagram.play_secondSlot a, chord_pack', Seed.eval]
  rfl

lemma congr (h : d.HasSeedFactorization n x b) {z : Seed G X}
    (k : x.gates ⊆ z.gates) (p : z.Plain → x.Plain)
    (e : ∀ C : PriceSystem ι, d.Trial C → ∀ τ, x.eval C τ = z.eval C τ) :
    d.HasSeedFactorization n z b :=
  let ⟨s,⟨a,r,f⟩,p0⟩ := h.has
  ⟨h.station, h.aux, s, ⟨a.weaken k, r, fun C T τ => by
    rw [← e C T τ]
    exact f C T τ⟩, p0 ∘ p⟩

open FlagTests Topology

private def reversedSkew (X : Reg ι) (a : ∀ i, AddCommGroup (X i)) (i : ι) :
    Equiv.Perm ((X ◇ₛ X) i) :=
  (Equiv.prodComm ..).trans ((skew (a i)).trans (Equiv.prodComm ..))

private def swing (X : Reg ι) (a : ∀ i, AddCommGroup (X i))
    (p q : ι → ℝ) (i : ι) : Equiv.Perm ((X ◇ₛ X) i) :=
  if p i ≤ q i then skew (a i) else reversedSkew X a i

private lemma pivot (L : FlagTemplateLaws C) (a : ∀ i, AddCommGroup (X i))
    (hw : (X.safe C.mood).Warm)
    {p q : ι → ℝ} {r v : ℝ} (hp : Tendsto p C.U (𝓝 r)) (hq : Tendsto q C.U (𝓝 v)) :
    let A := X.safe C.mood
    let z := C.ghz A r r ⊠ C.ghz A v v
    chord z (run (AdmissibleGate.perm (swing X a p q)) z) halfTime =
      C.flag A a r ((r+v)/2) ⊠ C.flag A a v ((r+v)/2) := by
  intro A z
  rcases Ultrafilter.eventually_or.mp
    (show ∀ᶠ i in C.U, p i ≤ q i ∨ q i < p i from .of_forall fun _ => le_or_gt ..) with g | g
  · have l := le_of_tendsto_of_tendsto hp hq g
    rw [AdmissibleGate.run_perm_congr (X := A ◇ A) (Y := A ◇ A)
      (e := swing X a p q) (e' := fun i => skew (a i))
      (g.mono fun _ hi => ite_eq_left hi), C.flag_of_le A a (show r ≤ (r+v)/2 by linarith only [l])]
    exact L.midpoint hw a l
  · have l : v ≤ r := le_of_tendsto_of_tendsto hq hp (g.mono fun _ hi => hi.le)
    apply (isometry_run swapG).injective
    have e : run swapG (run (AdmissibleGate.perm (reversedSkew X a)) z) =
        run (shear A a) (run swapG z) := by
      state_circuit
      hatch!
      intros; rfl
    rw [AdmissibleGate.run_perm_congr (X := A ◇ A) (Y := A ◇ A)
      (e := swing X a p q) (e' := reversedSkew X a)
      (g.mono fun _ hi => ite_eq_right hi.not_ge),
      (isometry_run swapG).map_chord, e, run_swap,
      C.flag_of_le A a (show v ≤ (r+v)/2 by linarith only [l])]
    rw [run_swap, add_comm r]
    exact L.midpoint hw a l

def initialCost (n : ℕ) := heat (3*n) + heat (3*n) + 1

private lemma flagAll (wc : d.crew n X) (pow : Powered d.L X)
    (a : ∀ i, AddCommGroup (X i)) {p t : ι → ℝ}
    (hp : ∀ i, |p i| ≤ n*d.k) (ht : ∀ i, |t i| ≤ n*d.k) :
    ∃ c : Cable (X ◇ₛ X),
      d.HasSeedFactorization (initialCost n) (Seed.flag (G := G) X a p t) c := by
  let q i := 2 * t i - p i
  let f : Bool → Script G (X ◇ₛ X)
    | false => .ident _
    | true => .perm (swing X a p q)
  have wc3 := wc.more (by omega : n ≤ 3*n)
  have le : (n:ℝ)*d.k ≤ ((3*n:ℕ):ℝ)*d.k :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) d.hk.le
  have hq i : |q i| ≤ ((3*n:ℕ):ℝ)*d.k := by
    unfold q; push_cast
    exact abs_le.mpr ⟨by linarith only [abs_le.mp (hp i), abs_le.mp (ht i)],
      by linarith only [abs_le.mp (hp i), abs_le.mp (ht i)]⟩
  refine ⟨_, (Station.wire wc3 pow (fun i => (hp i).trans le)).tensor
      (Station.wire wc3 pow hq),
    .refl _, .leaf f, ⟨⟨Nat.zero_le _, ?_⟩,
      fun U => d.flagCost X U (limUnder U q) (limUnder U t),
      fun C T τ => ?_⟩, fun _ => rfl⟩
  · rintro (_|_) <;> simp [f]
  refine ⟨_, (T.meter_flag wc3 pow a (lim_score (.of_forall hq))
    ((lim_score (.of_forall ht)).trans le)).mono
      (d.pay_mono (by unfold initialCost; omega)), ?_⟩
  simp only [EvaluationDiagram.play_leaf, endpoint, Cable.eval, f,
    Script.play_ident, Script.play_perm, Seed.eval]
  have pl := tendsto_score (U := C.U) (.of_forall hp)
  have tl := tendsto_score (U := C.U) (.of_forall ht)
  have ql : Tendsto q C.U (𝓝 (2 * limUnder C.U t - limUnder C.U p)) :=
    (tl.const_mul _).sub pl
  have e : (limUnder C.U p + limUnder C.U q)/2 = limUnder C.U t := by
    rw [ql.limUnder_eq]; ring
  rw [pivot T.flagTemplateLaws a (wc.warm T pow) pl (tendsto_score (.of_forall hq)), e]

lemma flag {a : ∀ i, AddCommGroup (X i)} {p t : ι → ℝ}
    (h : d.InputBounds n (Seed.flag (G := G) X a p t)) :
    ∃ c : Cable (X ◇ₛ X),
      d.HasSeedFactorization (initialCost n) (Seed.flag (G := G) X a p t) c := by
  let x : Seed G X := .flag X a p t
  obtain ⟨pw,hp,ht⟩ := h.tepid.clamp (mul_nonneg (Nat.cast_nonneg _) d.hk.le)
  obtain ⟨c,g⟩ := flagAll (G := G) h.crew pw a hp ht
  change d.HasSeedFactorization _ (x.clamp (n*d.k)) c at g
  refine ⟨c,g.congr (by simp [x]) (fun _ => trivial) fun C T τ =>
    (h.tepid.narrow T.ultra).eval_clamp⟩

lemma ghz {p t : ι → ℝ} (h : d.InputBounds n (Seed.ghz (G := G) X p t)) :
    ∃ c : Cable (X ◇ₛ X), d.HasSeedFactorization (initialCost n) (Seed.ghz (G := G) X p t) c := by
  let q i := max (p i) (t i)
  obtain ⟨pw,hp,ht⟩ := h.tepid
  have hf : d.InputBounds n (Seed.flag (G := G) X (fun _ => someAdd _) p q) := by
    refine ⟨h.crew, ⟨pw,hp, ?_⟩, h.depth⟩
    filter_upwards [hp,ht] with i hi hj
    unfold q
    rcases max_choice (p i) (t i) with e | e <;> rwa [e]
  obtain ⟨c,g⟩ := flag hf
  refine ⟨c,g.congr (by simp) (fun _ => trivial) fun C T τ => ?_⟩
  have e : limUnder C.U q = max (limUnder C.U p) (limUnder C.U t) :=
    ((tendsto_score (hp.filter_mono T.ultra)).max (tendsto_score (ht.filter_mono T.ultra))).limUnder_eq
  rw [Seed.eval, Seed.eval, e, C.flag_of_le _ _ (le_max_left ..), C.ghz_max]

end HasSeedFactorization

/-- Format budget for one factorization, as a function
of initial budget and depth bound. -/
def towerCost (n : ℕ) : ℕ → ℕ
  | 0 => HasSeedFactorization.initialCost n
  | l+1 => larger (towerCost n l + towerCost n l + 3)

omit [OperatorBounds] in
private lemma fst_le_tower (n l : ℕ) : HasSeedFactorization.initialCost n ≤ towerCost n l := by
  induction l with
  | zero => exact le_refl _
  | succ l g =>
    rw [towerCost, larger]
    omega

omit [OperatorBounds] in
private lemma add_le_tower (n l : ℕ) : n+n ≤ towerCost n l :=
  le_trans (by unfold HasSeedFactorization.initialCost; have := le_heat (3*n); omega) (fst_le_tower n l)

/-- Uniform single-source factorization, one input. -/
theorem solo (h : d.InputBounds n x) {l : ℕ} (hl : x.depth ≤ l) :
    ∃ (A : Reg ι) (b : Cable (X ◇ₛ A)), d.HasSeedFactorization (towerCost n l) x b := by
  induction x generalizing l with
  | O => exact ⟨_,_, (HasSeedFactorization.O h.crew).mono (add_le_tower ..)⟩
  | flag =>
    obtain ⟨_,k⟩ := HasSeedFactorization.flag h
    exact ⟨_,_, k.mono (fst_le_tower ..)⟩
  | ghz =>
    obtain ⟨_,k⟩ := HasSeedFactorization.ghz h
    exact ⟨_,_, k.mono (fst_le_tower ..)⟩
  | tensor x y i j =>
    rw [Seed.depth] at hl; obtain _|l := l
    · omega
    obtain ⟨_,_,u⟩ := i h.of_tensor.1 (l := l) (by omega)
    obtain ⟨_,_,v⟩ := j h.of_tensor.2 (l := l) (by omega)
    obtain ⟨_,g⟩ := u.tensor v
    exact ⟨_,_, g.mono (by rw [towerCost, larger]; omega)⟩
  | seg t x y i j =>
    rw [Seed.depth] at hl; obtain _|l := l
    · omega
    obtain ⟨_,_,u⟩ := i h.of_seg.1 (l := l) (by omega)
    obtain ⟨_,_,v⟩ := j h.of_seg.2 (l := l) (by omega)
    obtain ⟨a,b⟩ := u.bridge v
    rw [towerCost]
    exact ⟨_,_, a.seg b t⟩
  | perm e x i =>
    rw [Seed.depth] at hl; obtain _|l := l
    · omega
    obtain ⟨_,_,u⟩ := i h.of_perm (l := l) (by omega)
    obtain ⟨_,g⟩ := u.perm e
    exact ⟨_,_, g.mono (by rw [towerCost, larger]; omega)⟩
  | gate p x i =>
    rw [Seed.depth] at hl; obtain _|l := l
    · omega
    obtain ⟨_,_,u⟩ := i h.of_gate.1 (l := l) (by omega)
    have hp := h.of_gate.2.trans ((Nat.le_add_right ..).trans (add_le_tower n l))
    exact ⟨_,_, (u.gate hp).mono (by rw [towerCost, larger]; omega)⟩

def pairFactorCost (n : ℕ) := towerCost n n + towerCost n n + 3

/-- Uniform single-source factorization, two inputs. -/
theorem duet {z : Bool → Seed G X} (h : ∀ i, d.InputBounds n (z i)) :
    ∃ (A : Reg ι) (b : Cable (X ◇ₛ A)), ∀ i, d.HasSeedFactorization (pairFactorCost n) (z i) b := by
  obtain ⟨_,_,a⟩ := solo (h false) (h false).depth
  obtain ⟨_,_,b⟩ := solo (h true) (h true).depth
  obtain ⟨u,v⟩ := a.bridge b
  exact ⟨_,_, Bool.forall_bool.mpr ⟨u,v⟩⟩

def refrain (n : ℕ) : ℕ → ℕ
  | 0 => pairFactorCost n
  | l+1 => larger (refrain n l)

/-- After spectator dilution. -/
theorem reprise {z : Bool → Seed G X} (h : ∀ i, d.InputBounds n (z i)) (l : ℕ) :
    ∃ (A : Reg ι) (b : Cable (X ◇ₛ A)),
      DivPow A X ∧ d.Station (refrain n l) b ∧ ∀ i, ∃ s,
        d.Sings (refrain n l) ((3/4)^l * pairFactorCost n) (z i) b s := by
  induction l with
  | zero =>
    obtain ⟨_,_,a⟩ := duet h
    rw [refrain, pow_zero, one_mul]
    exact ⟨_,_, (a false).aux, (a false).station,
      fun i => let ⟨s,k,_⟩ := (a i).has; ⟨s,k⟩⟩
  | succ l ih =>
    obtain ⟨_,_,a,c,k⟩ := ih
    rw [refrain, pow_succ', mul_assoc]
    exact ⟨_,_, a.prod a, c.widen, fun i => let ⟨_,e⟩ := k i; e.dilute⟩

end EvaluationScale
end OAI.NumberTheory.Transcendence.VolumeComparison

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit PeriodBounds ShiftedLattice Filter

theorem CommonInput.of_prerequisites [OperatorBounds] : CommonInput where
  ready n ε he :=
    let ⟨_, _, k⟩ := BlockFormula.feast.available n
    let ⟨a⟩ := k ε he
    ⟨a.maker.toMaker⟩

end OAI.NumberTheory.Transcendence.VolumeComparison
