module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FTower
public import OAI.NumberTheory.Transcendence.Exponential.RR.SSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy
public import OAI.NumberTheory.Transcendence.MatrixApprox.Coords

/-!
# Block continuation and tests

After projecting a base curve down to an open line, the monodromy
calculation for continuation takes place in blocks (induction of
representations, or pushforward of local systems). We set up the
paths, transition matrices and needed rank estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

section

variable {G : Type} [Group G]

/-- Multiplicative slack for rank comparisons on one group element. -/
def Cost (s : Set G) (x : G) (w : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    (f g : G →* Matrix I I ℂ) (r : ℝ),
    (∀ y ∈ s, LowRank r (f y - g y)) → LowRank (r*w) (f x - g x)

lemma Cost.exists {s : Set G} (hs : Subgroup.closure s = ⊤) (x : G) : ∃ w, Cost s x w := by
  have hx : x ∈ Subgroup.closure s := by simp [hs]
  induction hx using Subgroup.closure_induction with
  | mem y h => exact ⟨1, fun _ _ _ a => by rw [mul_one]; exact a y h⟩
  | one =>
    exact ⟨0, fun _ _ _ _ => by rw [map_one,map_one,sub_self,mul_zero]; exact .zero⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u+v, fun f g r a => ?_⟩
    rw [mul_add,map_mul,map_mul]
    exact (hu f g r a).mul_sub_mul (hv f g r a)
  | inv x _ hx =>
    obtain ⟨u,hu⟩ := hx
    refine ⟨u, fun f g r a => ?_⟩
    have h := ((((hu f g r a).mul_right (g x⁻¹)).mul_left (f x⁻¹))).neg
    rw [Matrix.sub_mul, ← map_mul g, Matrix.mul_sub, ← Matrix.mul_assoc, ← map_mul f,
      inv_mul_cancel, mul_inv_cancel, map_one, map_one, Matrix.one_mul,
      Matrix.mul_one, neg_sub] at h
    exact h

end

section
variable {B V W J : Type} [DecidableEq B]

/-- Write blocks according to a permutation. -/
def blocks (σ : Equiv.Perm B) (M : B → Matrix V W ℂ) : Matrix (V × B) (W × B) ℂ :=
  of fun i j => if σ i.2 = j.2 then M i.2 i.1 j.1 else 0

variable (σ : Equiv.Perm B)

lemma blocks_sub (M N : B → Matrix V W ℂ) :
    blocks σ (fun b => M b - N b) = blocks σ M - blocks σ N := by
  ext
  simp [blocks]
  split <;> simp

lemma blocks_amplify [DecidableEq W] (M : B → Matrix V V ℂ) :
    amplify W (blocks σ M) = blocks σ (fun b => 1 ⊗ₖ M b) := by
  ext
  simp [amplify, blocks]

variable [Fintype B]

lemma blocks_mul [Fintype W] (M : B → Matrix V W ℂ) (N : Matrix (W × B) J ℂ)
    (v b j) :
    (blocks σ M * N) (v,b) j =
      (M b * N.submatrix (fun w => (w, σ b)) id) v j := by
  simp [blocks, Matrix.mul_apply, Fintype.sum_prod_type]

lemma blocks_left [Fintype V] (M : B → Matrix V W ℂ) (C : Matrix J V ℂ) :
    (C ⊗ₖ 1) * blocks σ M = blocks σ (fun b => C * M b) := by
  ext
  rw [mul_apply, Fintype.sum_prod_type]
  simp [one_apply]
  simp [blocks, Matrix.mul_apply, Finset.sum_ite_irrel]

lemma blocks_right [Fintype W] (M : B → Matrix V W ℂ) (C : Matrix W J ℂ) :
    blocks σ M * (C ⊗ₖ 1) = blocks σ (fun b => M b * C) := by
  ext ⟨v,b⟩
  rw [blocks_mul]
  simp [blocks, Matrix.mul_apply, one_apply, Finset.sum_ite_irrel]

lemma blocks_low [Fintype V] [Fintype W] {M : B → Matrix V W ℂ} {r : B → ℝ}
    (h : ∀ b, LowRank (r b) (M b)) :
    LowRank (∑ b, r b) (blocks σ M) := by
  have : blocks σ M = (blockDiagonal M).submatrix id (fun p => (p.1, σ.symm p.2)) := by
    ext
    simp [blockDiagonal_apply, blocks, ← σ.eq_symm_apply]
  rw [this]
  exact (LowRank.blockDiagonal h).submatrix ..

end

variable {k : Type} [Field k] {l : Line k} {A : Cover l}
  (a : Point k A) (σ : k →+* ℂ)

def center : U (l.poles σ) := A.proj σ (a.extend σ)

abbrev Block := A.Fiber σ (center a σ)

def first : Block a σ := ⟨a.extend σ, rfl⟩

variable {a} {σ}

/-- Paths for block labeling at one embedding. -/
structure Paths (g : Tests a) (σ : k →+* ℂ) where
  path (u : Block a σ) : πpath (a.extend σ) u.val
  base : path (first a σ) = .refl _

lemma Paths.nonempty [CurveTopo] [CurveConn] (geo : GeoConn k A) (g : Tests a) :
    Nonempty (Paths g σ) := by
  classical
  have := geo.pathConnected σ
  exact ⟨⟨Function.update (fun _ => .mk (PathConnectedSpace.somePath ..))
    (first a σ) (.refl _), Function.update_self ..⟩⟩

namespace Paths

variable {g : Tests a} (p : Paths g σ) {y z : U (l.poles σ)}

def route (q : πpath (center a σ) y) (u : Block a σ) :=
  (p.path u).trans (A.lift q u)

lemma route_first (q : πpath (center a σ) y) :
    p.route q (first a σ) = A.lift q (first a σ) := by
  rw [route, base]
  exact Path.Homotopic.Quotient.refl_trans _

/-- Close a lifted loop, then reverse. -/
def loop (γ : πpath (center a σ) (center a σ)) (u : Block a σ) :
    πpath (a.extend σ) (a.extend σ) :=
  ((p.route γ u).trans (p.path (A.monodromy γ u)).symm).symm

open Path.Homotopic.Quotient in
lemma route_trans (q : πpath (center a σ) y) (q' : πpath y z) (u : Block a σ) :
    p.route (q.trans q') u = ((p.route q u).trans (A.lift q' _)).cast rfl
      (congrArg Subtype.val (A.monodromy_trans q q' u)) := by
  rw [route, Cover.lift_trans, route, trans_assoc, πpath.cast_trans (p.path u) _ rfl rfl]
  simp

open Path.Homotopic.Quotient in
lemma route_loop (γ : πpath (center a σ) (center a σ)) (q : πpath (center a σ) y)
    (u : Block a σ) :
    p.route (γ.trans q) u =
      ((p.loop γ u).symm.trans (p.route q (A.monodromy γ u))).cast rfl
      (congrArg Subtype.val (A.monodromy_trans γ q u)) := by
  rw [p.route_trans, loop, πpath.symm_symm, trans_assoc]
  unfold route
  rw [← trans_assoc _ (p.path _),
    symm_trans, refl_trans]

end Paths

/-- Loop in the shadow for requesting a given monodromy. -/
def shadow (γ : πpath (a.extend σ) (a.extend σ)) :
    πpath (center a σ) (center a σ) :=
  γ.symm.map (A.projC σ)

lemma shadow_first (γ : πpath (a.extend σ) (a.extend σ)) :
    A.monodromy (shadow γ) (first a σ) = first a σ := by
  refine A.monodromy_eq _ _ _ γ.symm ?_
  simp [shadow, center, first]

namespace Paths

variable {g : Tests a} (p : Paths g σ)

lemma loop_shadow (γ : πpath (a.extend σ) (a.extend σ)) :
    p.loop (shadow γ) (first a σ) = γ := by
  have h (u : Block a σ) (e : u = first a σ) :
      ((γ.symm.cast rfl (congrArg Subtype.val e)).trans (p.path u).symm).symm = γ := by
    subst u
    rw [p.base]
    change ((γ.symm.cast rfl rfl).trans (Path.Homotopic.Quotient.refl (a.extend σ)).symm).symm = γ
    simp
  rw [loop, p.route_first]
  have e := A.lift_unique (shadow γ) (first a σ) (first a σ) γ.symm
    (by simp [shadow, center, first])
  rw [e]
  exact h _ (shadow_first γ)

open scoped Classical

/-- Weight billing one test cost per block. -/
abbrev scene : S.Scene where
  A := l.poles σ
  x := center a σ
  weight γ := ∑ u, (Cost.exists (g.generates σ) (p.loop γ u)).choose
  Block := Block a σ
  first := first a σ

variable [Algebra k qbar] {Y : FinEt k A} {D I α : Type}
  [Fintype α] [Fintype I] [DecidableEq I]
  (ω : α → Ω[A⁄k]) (M : α → Matrix I I k) (e : D ≃ Sheet Y a) (v : Sol σ qbar)

/-- Predicted transitions under continuation. -/
def transitions (γ : πpath (center a σ) (center a σ)) :
    Matrix ((D × I) × p.scene.Block) ((D × I) × p.scene.Block) ℂ :=
  blocks (B := p.scene.Block) (A.monodromy γ) (fun u => monodromy ω M e v (p.loop γ u))

lemma transitions_shadow (γ : Loops a σ) (i j) :
    p.transitions ω M e v (shadow γ) (i,p.scene.first) (j,p.scene.first) =
    monodromy ω M e v γ i j := by
  rw [transitions, blocks, of_apply, ite_eq_left (shadow_first γ)]
  change monodromy ω M e v (p.loop (shadow γ) (first a σ)) i j = _
  rw [p.loop_shadow]

variable [IsAnalyticCurve (Sol σ A)]

lemma monodromy_zero (γ : Loops a σ) :
    monodromy ω (0 : α → Matrix I I k) e v γ = sheets e v γ ⊗ₖ 1 :=
  congrArg _ (Stops.parallel_zero ω γ)

variable [DecidableEq D]

lemma cheap (γ : πpath (center a σ) (center a σ)) (i) :
    ∃ j, ∀ j', p.transitions ω (0 : α → Matrix I I k) e v γ i j' =
      if j' = j then 1 else 0 := by
  rcases i with ⟨⟨d,i⟩,u⟩
  refine ⟨⟨⟨(loopPerm e v (p.loop γ u)).symm d, i⟩, A.monodromy γ u⟩, ?_⟩
  rintro ⟨⟨d',j⟩,t⟩
  simp only [transitions, blocks, of_apply, monodromy_zero, kroneckerMap_apply,
    sheets_apply, one_apply, Prod.mk.injEq]
  simp only [Equiv.eq_symm_apply]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr ⟨fun ⟨a,b,c⟩ => ⟨⟨c,b.symm⟩,a.symm⟩,
    fun ⟨⟨c,b⟩,a⟩ => ⟨a.symm,b.symm,c⟩⟩ rfl rfl

variable [Fintype D] {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]

lemma low {r : ℕ} (h : Stops M r) {τ : ℝ} (C : Coord (W × D × J) (D × I) ℂ)
    (pass : Passes ω M e g v C.mat C.inv τ) (γ : πpath (center a σ) (center a σ)) :
    LowRank (τ * p.scene.weight γ * Fintype.card (D × I))
      ((C.mat ⊗ₖ 1) * p.transitions ω M e v γ * (C.inv ⊗ₖ 1) -
        amplify W (p.transitions ω (0 : α → Matrix J J k) e v γ)) := by
  rw [transitions, transitions, blocks_amplify, blocks_left, blocks_right, ← blocks_sub,
    mul_right_comm]
  dsimp only [scene]
  rw [Finset.mul_sum]
  refine blocks_low _ (fun u => ?_)
  rw [monodromy_zero]
  let full : Loops a σ →* Matrix (W × D × J) (W × D × J) ℂ :=
    { toFun := fun δ => C.change C (monodromy ω M e v δ)
      map_one' := by rw [h.monodromy_one, C.change_one]
      map_mul' := fun _ _ => by rw [h.monodromy_mul, C.change_mul C] }
  let cheapRep : Loops a σ →* Matrix (W × D × J) (W × D × J) ℂ :=
    { toFun := fun δ => 1 ⊗ₖ (sheets e v δ ⊗ₖ 1)
      map_one' := by rw [sheets_one, one_kronecker_one, one_kronecker_one]
      map_mul' := fun _ _ => by rw [sheets_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul] }
  exact (Cost.exists (g.generates σ) (p.loop γ u)).choose_spec full cheapRep _ pass

end Paths

/-! ## Endpoints in a tower -/

section
variable {Y : FinEt k A} {x y : Sol σ A}

lemma travel_symm (q : πpath x y) :
    travel Y q.symm = (travel Y q).symm := PathAction.act_symm ..

lemma travel_cast (q : πpath x y) (s : Over Y x) {z} (h : z = y) :
    (travel Y (q.cast rfl h) s).val = (travel Y q s).val := by
  subst z; simp

end

variable {x y z : U (l.poles σ)}

lemma Tower.travel_lift (T : Tower A) (q : πpath x y)
    (u : A.Fiber σ x) (s : Over T.Y u.val) :
    T.overFiber (A.monodromy q u).property (travel T.Y (A.lift q u) s) =
    T.Z.monodromy q (T.overFiber u.property s) := by
  apply Eq.symm
  obtain ⟨γ,hγ⟩ := (Covering.monodromy_eq_iff (T.Y.proj_finCovering σ).covering
    (A.lift q u) s (travel T.Y (A.lift q u) s)).mp rfl
  refine T.Z.monodromy_eq _ _ _ γ ?_
  -- Project γ via A.
  erw [πpath.map_congr _ (f := T.Z.projC σ) (g := (A.projC σ).comp (T.Y.proj σ))
        (fun p => Subtype.ext (T.z_restrict p).symm),
    Path.Homotopic.Quotient.map_comp, hγ,
    Path.Homotopic.Quotient.map_cast, A.proj_lift,
    Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast]

namespace Paths

variable {g : Tests a} (p : Paths g σ)
  [Algebra k qbar] {T : Tower A} {D I α H : Type}
  [Fintype α] [Fintype I] [DecidableEq I]
  (ω : α → Ω[A⁄k]) (M : α → Matrix I I k) (e : D ≃ Sheet T.Y a) (v : Sol σ qbar)

/-- Sheet above endpoint. -/
def endpoint (q : πpath (center a σ) y) (u : Block a σ) (d : D) :
    T.Z.Fiber σ y :=
  T.overFiber (A.monodromy q u).property (travel T.Y (p.route q u) (frame e v d))

lemma endpoint_trans (q : πpath (center a σ) y) (q' : πpath y z) (u : Block a σ) (d : D) :
    p.endpoint e v (q.trans q') u d =
    T.Z.monodromy q' (p.endpoint e v q u d) := by
  rw [endpoint, endpoint, ← T.travel_lift q' (A.monodromy q u)]
  refine Subtype.ext ?_
  dsimp only [Tower.overFiber]
  rw [p.route_trans, travel_cast, travel_trans]

lemma endpoint_first (q : πpath (center a σ) y) (d : D) :
    p.endpoint e v q (first a σ) d =
    T.Z.monodromy q (T.overFiber rfl (frame e v d)) := by
  rw [endpoint, p.route_first]
  exact T.travel_lift q (first a σ) (frame e v d)

lemma endpoint_inj (q : πpath (center a σ) y) (u u' : Block a σ) (d d' : D) :
    p.endpoint e v q u d = p.endpoint e v q u' d' ↔ u = u' ∧ d = d' := by
  constructor
  · intro h
    have hr (x : Block a σ) (j) :
        (p.endpoint e v q x j).val.restrict A = (A.monodromy q x).val :=
      (travel T.Y (p.route q x) (frame e v j)).property
    have hu : u = u' := (A.monodromy q).injective (Subtype.ext (by rw [← hr u d, h, hr]))
    subst u'
    exact ⟨rfl, (frame e v).injective
      ((travel T.Y (p.route q u)).injective (Subtype.ext (congrArg (fun x : T.Z.Fiber σ y => x.val) h)))⟩
  · rintro ⟨rfl,rfl⟩; rfl

lemma endpoint_loop (γ : πpath (center a σ) (center a σ))
    (q : πpath (center a σ) y) (u : Block a σ) (d : D) :
    p.endpoint e v (γ.trans q) u d =
    p.endpoint e v q (A.monodromy γ u) ((loopPerm e v (p.loop γ u)).symm d) := by
  refine Subtype.ext ?_
  dsimp only [endpoint, Tower.overFiber]
  rw [p.route_loop, travel_cast, travel_trans, travel_symm]
  simp [loopPerm]

variable (f : H → T.Z)

def slot (q : πpath (center a σ) y) (u : Block a σ) : Matrix D H ℂ :=
  of fun d j => (p.endpoint e v q u d).val (f j)

def value (q : πpath (center a σ) y) :
    Matrix ((D × I) × Block a σ) (H × I) ℂ :=
  of fun x j =>
    (p.slot e v f q x.2 ⊗ₖ parallel ω M (p.route q x.2).symm) x.1 j

lemma value_rows (q : πpath (center a σ) y) (u : Block a σ) :
    (p.value ω M e v f q).submatrix (fun i => (i,u)) id =
    p.slot e v f q u ⊗ₖ parallel ω M (p.route q u).symm := rfl

variable [Fintype D]

lemma slot_loop (γ : πpath (center a σ) (center a σ))
    (q : πpath (center a σ) y) (u : Block a σ) :
    p.slot e v f (γ.trans q) u =
    sheets e v (p.loop γ u) * p.slot e v f q (A.monodromy γ u) := by
  classical
  ext
  simp [slot, endpoint_loop, mul_apply, sheets_apply, ← Equiv.eq_symm_apply]

lemma value_transition [IsAnalyticCurve (Sol σ A)] {r : ℕ} (h : Stops M r)
    (γ : πpath (center a σ) (center a σ)) (q : πpath (center a σ) y) :
    p.value ω M e v f (γ.trans q) =
      p.transitions ω M e v γ * p.value ω M e v f q := by
  classical
  ext ⟨i,u⟩ j
  rw [transitions, blocks_mul, value_rows, monodromy, ← mul_kronecker_mul, value, of_apply]
  rw [slot_loop, p.route_loop, ← πpath.cast_symm, parallel_cast, πpath.symm_of_trans,
    πpath.symm_symm, h.parallel_trans]

end Paths

end OAI.NumberTheory.Transcendence.Exponential.RR.F
