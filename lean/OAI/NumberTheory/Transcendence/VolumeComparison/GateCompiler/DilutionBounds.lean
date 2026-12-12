module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Recipe
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.MidpointCost
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.DilutionCost
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Normalization
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PairRules
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.SimultaneousSorting

/-!
# Proof up to and including dilution

* `license` gets the restrictions on normalized leaves
  (depths, allowed gates, format).
* `RealizesLayout`: each leaf has been replaced by a successful
  midpoint recipe on the same auxiliary layout.
* `dish_good`: constructing that shared layout.
  Here the `reserve` recurrence is used twice nested,
  as we had it already in the bound on a single leaf.
* `raw_table`: the table bound on both plates together.
* `Topped`: adding the SortedPadding fill, aligning and budgeting.
  In particular the exact endpoint permutation gates:
  after the SortedPadding gate we have the same layout, so even the
  same Hall point (via the very pulse).
* Then evaluation/depths after any slots count.
* `service`: put together.

Credits as in `Recipe`, `WaferProof`, `RationProof`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula

open OAI.NumberTheory.Transcendence.Schanuel CAT Presentation Circuit PeriodBounds Seed Seed.PrimeAux

local infixr:35 " ◇ₛ " => Reg.prod

variable {ι : Type} {X Y : Reg ι} {G : Reg ι → Type} {d : EvaluationScale ι}
    {B D : Reg ι} {n m k : ℕ}

def Licensed (d : EvaluationScale ι) (n : ℕ) (l : List (Σ X, G X)) (a : Operand G G X) : Prop :=
  d.Bid n a ∧ a.seed.Stock ∧ a.finalGate.gates ⊆ l

lemma license {x : Seed G X} (h : d.InputBounds n x) :
    (tree x).depth ≤ primeBound n ∧
    (tree x).All (Licensed d (primeBound n) x.gates) := by
  constructor
  · unfold primeBound
    have := depth_tree h.depth
    omega
  have h' := h.mono (show n ≤ primeBound n from Nat.le_succ_of_le (Nat.le_add_left ..))
  have g : x.All fun X a => ⟨X,a⟩ ∈ x.gates := all_iff.mpr fun _ hg => hg
  have f := Rope.all_and.mpr ⟨tree_fits h'.tepid, tree_depths x⟩
  have j := Rope.all_and.mpr ⟨tree_stock x, tree_all g⟩
  exact (Rope.all_and.mpr ⟨f,j⟩).imp fun _ ⟨⟨t,l⟩,s,r⟩ =>
    ⟨EvaluationScale.bid_iff.mpr ⟨h'.crew,t,l.trans h'.depth⟩, s, fun _ => Script.all_iff.mp r.2 _⟩

public lemma all_layoutEndpoints (c : MidpointTree G X B) (P : Cable (X ◇ₛ B) → Prop) :
    (∀ b ∈ layoutEndpoints c, P b) ↔ (c.All fun a => ∀ v, P (a.bare.cable v)) := by
  induction c with
  | leaf => simp [layoutEndpoints]
  | seg _ _ _ i j =>
    rw [layoutEndpoints, Rope.All, ← i, ← j]
    simp [or_imp, forall_and]

lemma count_bounds {c : MidpointTree G X B} (h : c.depth ≤ k) :
    2 ≤ (layoutEndpoints c).length ∧ (layoutEndpoints c).length ≤ reserve 2 k := by
  induction c generalizing k with
  | leaf => exact ⟨le_rfl, le_reserve ..⟩
  | seg _ _ _ i j =>
    rw [Rope.depth] at h
    cases k with
    | zero => omega
    | succ k =>
      specialize i (k := k) (by omega)
      specialize j (k := k) (by omega)
      rw [layoutEndpoints, List.length_append, reserve]
      omega

section
variable [OperatorBounds] {s t : Rope ι (Operand G G X)}

structure RealizesLayout (d : EvaluationScale ι) (m : ℕ) (t : Rope ι (Operand G G X))
    (c : MidpointTree G X B) : Prop where
  forget : c.map Course.original = t
  ready : c.All fun a => Done d m a.original.seed a.bare

namespace RealizesLayout
variable {c : MidpointTree G X B}

lemma mono (h : RealizesLayout d m t c) (l : m ≤ k) :
    RealizesLayout d k t c :=
  ⟨h.forget, h.ready.imp fun _ ha => ha.mono l⟩

lemma seg {c' : MidpointTree G X B} (u) (h : RealizesLayout d m t c) (j : RealizesLayout d m s c') :
    RealizesLayout d m (.seg u t s) (.seg u c c') :=
  ⟨by rw [Rope.map, h.forget, j.forget], h.ready, j.ready⟩

lemma first (h : RealizesLayout d m t c) (j : Fit d X k D) :
    RealizesLayout d (m+k+2) t (c.map (.first D)) := by
  refine ⟨?_, h.ready.map fun _ ha => ha.append (.origin j.crew)⟩
  rw [← h.forget]; clear h
  induction c <;> simp [Course.first, *]

lemma last {c : MidpointTree G X D} (h : Fit d X m B) (j : RealizesLayout d k t c) :
    RealizesLayout d (m+k+2) t (c.map (.last B)) := by
  refine ⟨?_, j.ready.map fun _ ha => Done.prepend (.origin h.crew) ha⟩
  rw [← j.forget]; clear j
  induction c <;> simp [Course.last, *]

end RealizesLayout

def leafBudget (n : ℕ) := reserve (Made.zap n) n

lemma seedMidpoint_valid {a : Operand G G X} (h : d.Bid n a) (g : a.seed.Stock) :
    Made d (leafBudget n) a.seed (wafer d.L (a.seed.clamp (n*d.k))) :=
  (made h.offer.crew (g.clamp (n*d.k))
    (h.offer.tepid.clamp (mul_nonneg (Nat.cast_nonneg _) d.hk.le)) h.offer.clamp.depth).rephrase
    fun _ T _ => (h.offer.tepid.narrow T.ultra).eval_clamp

lemma dish_good (e : t.depth ≤ k) {l : List (Σ X, G X)}
    (h : t.All (Licensed d n l)) :
    let m := reserve (leafBudget n) k
    let p := dish d.L (n*d.k) t
    Fit d X m p.B ∧ RealizesLayout d m t p.menu := by
  induction t generalizing k with
  | leaf a =>
    obtain ⟨bid, stock, -⟩ := h
    have w := (seedMidpoint_valid bid stock).mono (le_reserve (leafBudget n) k)
    exact ⟨w.fit, rfl, w.done⟩
  | seg _ _ _ i j =>
    rw [Rope.depth] at e
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨f, p⟩ := i (k := k) (by omega) h.1
      obtain ⟨g, q⟩ := j (k := k) (by omega) h.2
      exact ⟨f.tensor g, RealizesLayout.seg _ (p.first g) (q.last f)⟩

variable {x : Bool → Seed G X}

structure Joint (d : EvaluationScale ι) (m : ℕ) (x : Bool → Seed G X) (p : JointLayout G X) : Prop where
  fit : Fit d X m p.B
  plated (i : Bool) : RealizesLayout d m (tree (x i)) (p.menu i)

def jointLayoutBudget (n : ℕ) :=
  let m := reserve (leafBudget (primeBound n)) (primeBound n)
  m+m+2

lemma raw_good (h : ∀ i, d.InputBounds n (x i)) :
    Joint d (jointLayoutBudget n) x (raw d n x) := by
  obtain ⟨f, p⟩ := dish_good (license (h false)).1 (license (h false)).2
  obtain ⟨g, q⟩ := dish_good (license (h true)).1 (license (h true)).2
  refine ⟨f.tensor g, ?_⟩
  rintro (_|_)
  · exact p.first g
  · exact q.last f

def covers (n : ℕ) := let r := reserve 2 (primeBound n); r+r

/-- Bound, including guest count. -/
def room (n : ℕ) := max (jointLayoutBudget n) (covers n)

lemma raw_table (h : ∀ i, d.InputBounds n (x i)) :
    SortedPadding.Table d (room n) (raw d n x).layoutEndpoints := by
  let p := raw d n x
  have j := raw_good h
  have st i := (all_layoutEndpoints (p.menu i) (d.Stage (room n))).mpr
    ((j.plated i).ready.imp fun _ a v => (a.stage v).mono (le_max_left ..))
  have ct i : (p.menu i).depth ≤ primeBound n := by
    rw [← Rope.depth_map _ Course.original, (j.plated i).forget]
    exact (license (h i)).1
  have c := count_bounds (ct false)
  change SortedPadding.Table _ _ (layoutEndpoints (p.menu false) ++ layoutEndpoints (p.menu true))
  constructor
  · rw [← List.length_pos_iff, List.length_append]; omega
  · intro b hb
    exact (List.mem_append.mp hb).elim (st false b) (st true b)
  · rw [List.length_append]
    exact (Nat.add_le_add c.2 (count_bounds (ct true)).2).trans (le_max_right ..)

end

lemma seats_power {L : ℕ} (h : Powered L X) (m : ℕ) : Powered L (seats X m) := by
  induction m with
  | zero => exact h
  | succ _ ih => exact joinPow h ih

/-! ## Filling -/

variable {f : Pan X B} {es : List (Cable (X ◇ₛ B))} {o : SortedPadding.Order ι}
variable {c : MidpointTree G X B} {a : Course G X B} {C : PriceSystem ι}

open EvaluationScale

lemma eval_eq [OperatorBounds] {b w : Cable X}
    (h : d.Stage m b) (k : d.Stage n w) (ev : ∀ i, b.layout d.step i = w.layout d.step i)
    (T : d.Trial C) :
    b.eval C = w.eval C := by
  refine Zone.ext ?_
  rw [← h.lat_pulse T, ← k.lat_pulse T]
  exact congrArg (Scroll.lat C)
    (Scroll.ext fun i => by rw [h.pp_pulse T, k.pp_pulse T, ev])

section

open Filter SortedPadding

/-- Price budget for filler. -/
def paddingCost (k j : ℕ) : ℕ := (j+1) * (heat k + 1)

lemma le_paddingCost (k j : ℕ) : k ≤ paddingCost k j :=
  (le_heat k).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

lemma halfWire [OperatorBounds] {s t : ι → ℝ} (h : d.Stage k (.wire X s))
    (q : d.Stage k (.wire X t)) :
    let b := Cable.wire X (fun i => (s i + t i) / 2)
    d.Station (heat k) b ∧
    ∀ C : PriceSystem ι, d.Trial C →
      chord ((Cable.wire X s).eval C) ((Cable.wire X t).eval C) halfTime = b.eval C := by
  refine ⟨.wire h.crew h.format.1 fun i => ?_, fun C T => ?_⟩
  · rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num), mul_two]
    exact (abs_add_le ..).trans (add_le_add (h.format.2 i) (q.format.2 i))
  · have s' := tendsto_score (U := C.U) (.of_forall h.format.2)
    have t' := tendsto_score (U := C.U) (.of_forall q.format.2)
    simp only [Cable.eval]
    rw [((s'.add t').div_const 2).limUnder_eq]
    exact filler_half T.flagTemplateLaws (h.crew.warm T h.format.1) ..

lemma halfPad_ok [OperatorBounds] {l : List (Slot X)} {b w : Cable X}
    (h : d.Stage k (pad l b)) (q : d.Stage k (pad l w)) :
    d.Station (paddingCost k l.length) (halfPad b w l) ∧
    ∀ C : PriceSystem ι, d.Trial C →
      chord ((pad l b).eval C) ((pad l w).eval C) halfTime = (halfPad b w l).eval C := by
  induction l with
  | nil =>
    exact ⟨.O (h.crew.more (le_paddingCost ..)), fun _ _ => chord_same ..⟩
  | cons s l ih =>
    rw [pad] at h q
    obtain ⟨a, i⟩ := halfWire h.of_tensor.1 q.of_tensor.1
    obtain ⟨u, j⟩ := ih h.of_tensor.2 q.of_tensor.2
    refine ⟨(a.tensor u).mono ?_, fun C T => ?_⟩
    · exact le_of_eq (by rw [List.length_cons]; unfold paddingCost; ring)
    · exact (chord_pack' ..).trans (congrArg₂ (· ⊠ ·) (i C T) (j C T))

end

structure Topped (d : EvaluationScale ι) (m k : ℕ) (es : List (Cable (X ◇ₛ B)))
    (o : SortedPadding.Order ι) (f : Pan X B) : Prop where
  table : SortedPadding.Table d m es
  first : f.seat ∈ es
  fill : SortedPadding.Filled d k es o f.tray

namespace Topped

lemma whole (p : Topped d m k es o f) {b} (h : b ∈ es) :
    d.Stage (m+k+1) (f.tray.whole b) :=
  (p.table.stage b h).tensor (p.fill.stage b h)

lemma room_whole (m k : ℕ) :
    m+k+1+1 ≤ m + paddingCost k k + 2 :=
  Nat.add_le_add_right (Nat.add_le_add_left (le_paddingCost k k) m) 2

lemma stage (p : Topped d m k es o f) :
    d.Stage (m + paddingCost k k + 2) f.base :=
  ((p.whole p.first).perm _).mono (room_whole m k)

variable [OperatorBounds]

lemma align (p : Topped d m k es o f) (v : Bool) (h : a.bare.cable v ∈ es)
    (T : d.Trial C) :
    run (AdmissibleGate.perm (a.perm f v)) (f.base.eval C) =
      ((a.bite f).cable v).eval C := by
  let assoc : ∀ i, ((X ◇ₛ B) ◇ₛ f.tray.F) i ≃ (X ◇ₛ f.A) i :=
    fun _ => Equiv.prodAssoc ..
  have i := eval_eq ((p.whole p.first).perm _) (p.whole h)
    (p.fill.layout _ p.first _ h _) T
  rw [Cable.eval.eq_4] at i
  change _ = ((f.tray.whole (a.bare.cable v)).perm (Y := X ◇ₛ f.A) assoc).eval C
  rw [Cable.eval.eq_4, ← i, Pan.base, Cable.eval.eq_4]
  state_circuit; hatch!; intros; rfl

lemma side (p : Topped d m k es o f) (h : ∀ v, a.bare.cable v ∈ es) :
    SpectatorBounds d (paddingCost k k) (a.pad f) := by
  obtain ⟨i,j⟩ := halfPad_ok (p.fill.stage _ (h false)) (p.fill.stage _ (h true))
  have l : paddingCost k f.tray.slots.length ≤ paddingCost k k :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ p.fill.length)
  exact ⟨fun v => (p.fill.stage _ (h v)).mono (le_paddingCost ..), (i.mono l).cost, fun T => j _ T⟩

end Topped

/-! ## Evaluation and dilution -/

variable [OperatorBounds]

lemma Done.midpoint {u : Operand G G X} {v : PairedExpression X B}
    (h : Done d k u.seed v) (T : d.Trial C) (τ : Program C.mood G) :
    Midpoint C τ u v := by
  refine ⟨h.mid T τ, ?_⟩
  simp only [Script.play]
  rw [Script.eval, Script.eval_ident]
  exact (h.mid T τ).act _

public lemma bare (d : EvaluationScale ι) (n : ℕ) (a : Operand G G X)
    (h : d.Bid n a) (g : a.seed.Stock)
    (C : PriceSystem ι) (T : d.Trial C) (τ : Program C.mood G) :
    Midpoint C τ a (wafer d.L (a.seed.clamp (n*d.k))).bite :=
  (seedMidpoint_valid h g).done.midpoint T τ

variable {x : Seed G X} {K : ℝ} {u : List (Σ X, G X)}

lemma bounds_of_padding (p : Topped d m k es o f) (mem : ∀ v, a.bare.cable v ∈ es)
    (h : Done d m a.original.seed a.bare)
    (lic : Licensed d (primeBound n) u a.original) :
    PerLeaf d n u f (((m + paddingCost k k + 2 : ℕ) : ℝ)*d.R) a := by
  have s := p.side mem
  have done : Done d (m + paddingCost k k + 2) a.original.seed (a.bite f) := h.append s
  obtain ⟨r,pr⟩ := done.price
  refine ⟨lic.1, lic.2.1, lic.2.2, ⟨r, fun _ T => (pr _ T).sq⟩, ?_⟩
  intro _ C T τ
  have w := pr C T
  have e v := p.align v (mem v) T
  have l : tasting C τ f.base (a.pair f) =
      a.original.eval C τ τ ⊠ (a.bite f).spectator C := by
    unfold tasting Course.pair endpoint
    rw [Script.play_seq, Script.play_seq, Script.play_perm, Script.play_perm, e, e]
    exact (done.midpoint T τ).gated
  refine ⟨w.balanced, w.bound, h.midpoint T τ, s.mid T, e, done.mid T τ, l, fun j => ?_⟩
  change EvaluationDiagram.terminal C τ f.base (a.pair f) = _ at l
  refine ⟨terminal_place l j, ?_, ?_⟩ <;> rw [serve, EvaluationDiagram.read_expand]
  · exact play_dilutePair l j
  · exact bound_dilutePair l w.balanced j

lemma error (t : c.All (PerLeaf d n u f K))
    (T : d.Trial C) (τ : Program C.mood G) (m : ℕ) :
    dist ((orders f m c).read C.U (endpoint C τ (f.baseline m)))
      ((spell (c.map Course.original)).eval C τ ⊠ hallO C _) ≤ K / √(m+1:ℝ) := by
  induction c with
  | leaf a =>
    have g := (show PerLeaf d n u f K a from t).midpointBounds C T τ
    exact (g.diluted m).error.trans_le (div_le_div_of_nonneg_right g.price (by positivity))
  | seg v _ _ i j =>
    rw [Rope.map, spell, Seed.eval, pack_chord_right]
    refine (dist_chord_le ..).trans ?_
    obtain ⟨a, b⟩ := (Filter.limUnder C.U v).property
    exact convex_Iic (𝕜 := ℝ) _ (Set.mem_Iic.mpr (i t.1)) (Set.mem_Iic.mpr (j t.2))
      (sub_nonneg.mpr b) a (sub_add_cancel ..)

omit [OperatorBounds] in
lemma depth_dilutedScripts (c : MidpointTree G X B) (m : ℕ) :
    (orders f m c).depth = c.depth + (m + 1) :=
  Rope.depth_bind (.of_true fun _ => by rw [serve, EvaluationDiagram.depth_expand, dilutePair_depth])

omit [OperatorBounds] in
lemma PerLeaf.pay (h : PerLeaf d n u f K a) (m : ℕ) (e : primeBound n + 5 ≤ k) :
    (serve f m a).All fun s => s.depth ≤ k ∧ s.gates ⊆ u := by
  rw [serve, EvaluationDiagram.expand, Rope.all_bind]
  have g (v) : (a.pair f v).depth ≤ primeBound n + 2 ∧ (a.pair f v).gates ⊆ u := by
    simpa [Course.pair] using And.intro h.bid.finalGate h.gates
  exact (dilutePair_bound g m).imp fun _ r =>
    ⟨⟨(r _).1.trans e, (r _).2⟩, ⟨(r _).1.trans e, (r _).2⟩⟩

/-- Final budget for a table bound m and completion budget k. -/
def dilutionBudget (n m k : ℕ) : Budget :=
  let l := m + paddingCost k k + 2
  ⟨l, fun j => max (primeBound n + j + 5) (l+j*l+2)⟩

lemma RealizesLayout.inOrder (p : RealizesLayout d m (tree x) c) (h : d.InputBounds n x)
    (q : Topped d m k es o f) (mem : layoutEndpoints c ⊆ es) :
    InOrder d n (dilutionBudget n m k) x f c := by
  have g := (license h).2
  rw [← p.forget, Rope.all_map] at g
  have v := (all_layoutEndpoints c (· ∈ es)).mp (fun _ hm => mem hm)
  have leaves := (Rope.all_and.mpr ⟨v, Rope.all_and.mpr ⟨p.ready, g⟩⟩).imp
    (fun _ r => bounds_of_padding q r.1 r.2.1 r.2.2)
  refine ⟨p.forget, leaves, fun j => ?_, fun j => ?_, ?_⟩
  · rw [depth_dilutedScripts, ← Rope.depth_map c Course.original, p.forget]
    refine le_trans ?_ (le_max_left (primeBound n + j + 5) _)
    have e := (license h).1
    omega
  · exact (Rope.all_bind ..).mpr (leaves.imp fun _ a =>
      a.pay j ((by omega : primeBound n + 5 ≤ primeBound n + j + 5).trans (le_max_left ..)))
  · intro _ C T τ j
    rw [← eval_normalize C τ x, Seed.normalize, ← p.forget]
    exact error leaves T τ j

/-! ## Service -/

def tickets (n : ℕ) (r : ℕ) := dilutionBudget n (room n) (SortedPadding.budget (room n) r)

lemma layoutBudgets_valid (n : ℕ) : Flexible n (room n) (tickets n) := by
  constructor
  intro ι G X d x h p
  have t : SortedPadding.Table d (room n) p.layoutEndpoints := raw_table h
  refine ⟨t, ?_⟩
  intro r o ok
  have q : Topped d (room n) (SortedPadding.budget (room n) r) p.layoutEndpoints o (p.fill d.L o).pan :=
    ⟨t, by simp [JointLayout.fill, List.head?_eq_some_head t.nonempty], SortedPadding.claim_proof.filled t ok⟩
  have s := q.stage
  have j : Joint d (jointLayoutBudget n) x p := raw_good h
  exact {
    count := t.count.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    whole := fun _ v => (q.whole v).mono ((Nat.le_succ _).trans (Topped.room_whole ..))
    lay := s
    powered := seats_power (joinPow j.fit.powered (fun i => ⟨_, q.fill.size i⟩))
    stage := fun m => (table_stage s m).mono (le_max_right ..)
    ordered := fun i => ((j.plated i).mono (le_max_left ..)).inOrder (h i) q (by
      cases i
      · exact List.subset_append_left ..
      · exact List.subset_append_right ..) }

public theorem flexible (n : ℕ) : ∃ t b, Flexible n t b :=
  ⟨_, _, layoutBudgets_valid n⟩

public theorem service (n : ℕ) : ∃ b, Service n b := by
  refine ⟨tickets n (SortedPadding.mark (room n)), ⟨?_, ?_⟩⟩
  · intro _ _ _ d x h
    obtain ⟨t,j⟩ := (layoutBudgets_valid n).more d x h
    exact j _ _ (SortedPadding.claim_proof.open_standard t)
  · intro _ _ X d x h
    have u := (raw_good h).fit.div
    have v := SortedPadding.claim_proof.div (raw_table h)
    exact seats_div (u.prod (v.trans ((DivPow.refl X).prod u)))

end OAI.NumberTheory.Transcendence.VolumeComparison.BlockFormula
