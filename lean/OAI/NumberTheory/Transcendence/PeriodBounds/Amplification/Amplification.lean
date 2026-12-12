module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Layout
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DirectedIsometries
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic

/-!
# Amplification with a given supply

Index the directed system on trays; transitions pad with the specified
states. `Stock.Stack` is the completion. Includes W and tensor compatibility
for disjoint supplies. This uses the circuit and metric arguments in the Schanuel formalization.
Compare also `Schanuel.Microstates.Interpolation` (related results for a different
construction).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit

variable {R D : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type*} [∀ A, MetricSpace (X A)] [Wires X] [IsometricGates X]

structure Stock (X : R → Type*) (D : Type 1) where
  reg : D → R
  pad : ∀ d, X (reg d)

namespace Stock

variable (S : Stock X D) (I : D → Type 1) (A : R)

def flight : Flight (fun t : Tray S.reg I => X (A ◇ t.reg)) where
  hop h := Tray.pad S.pad h
  iso h := .of_dist_eq fun x y => by
    erw [(Tray.ramp h).pad_eq S.pad x, (Tray.ramp h).pad_eq S.pad y,
      dist_run, dist_pack_right]
  chain h k := Tray.pad_trans _ h k

def Stack := (S.flight I A).Summit

instance : MetricSpace (S.Stack I A) := inferInstanceAs (MetricSpace (S.flight I A).Summit)
instance : CompleteSpace (S.Stack I A) := inferInstanceAs (CompleteSpace (S.flight I A).Summit)
instance [∀ B, Space (X B)] : Space (S.Stack I A) := inferInstanceAs (Space (S.flight I A).Summit)

abbrev port : (S.flight I A).Port (S.Stack I A) := (S.flight I A).top

variable {I A} {J K : D → Type 1} {B C : R}

/-- Finite placement into the completion. -/
abbrev put (t : Tray S.reg I) : X (A ◇ t.reg) → S.Stack I A :=
  S.port I A t

lemma put_iso (t : Tray S.reg I) : Isometry (S.put (A := A) t) :=
  (S.port I A).iso t

lemma put_pad {t u : Tray S.reg I} (h : t ≤ u) (x : X (A ◇ t.reg)) :
    S.put u (Tray.pad S.pad h x) = S.put t x :=
  (S.port I A).compat h x

lemma put_turn {t u : Tray S.reg I} {g : t.reg ⇝ u.reg} (hg : Layout.Turn t.box u.box g)
    (x : X (A ◇ t.reg)) :
    S.put u (run (idG ⨷ g) x) = S.put t x := by
  have h : t ≤ u := Tray.le_def.mpr hg.bag_eq.le
  rw [← Tray.pad_turn S.pad h x hg, S.put_pad]

def base (I : D → Type 1) (x : X A) : S.Stack I A :=
  S.put .nil (x ⊠ vac)

lemma base_iso : Isometry (S.base (A := A) I) :=
  (S.put_iso .nil).comp (isometry_pack_right vac)

instance [Nonempty (X A)] : Nonempty (S.Stack I A) := ⟨S.base I (Classical.ofNonempty)⟩

lemma base_eq (t : Tray S.reg I) (x : X A) : S.base I x = S.put t (x ⊠ t.box.patch S.pad) := by
  rw [base, ← S.put_pad (Tray.nil_le t), Tray.pad_nil]

@[elab_as_elim] lemma induction {p : S.Stack I A → Prop} (cl : IsClosed {x | p x})
    (h : ∀ t x, p (S.put t x)) (x) : p x :=
  (S.port I A).induction cl h x

lemma put_congr {a b : Layout S.reg I B} {na nb} (eq : a = b) (x : X (A ◇ B)) :
    S.put ⟨B,a,na⟩ x = S.put ⟨B,b,nb⟩ x := by subst b; rfl

section Rename

variable (f : Rename I J)

def move : S.Stack I A → S.Stack J A :=
  (S.port I A).lift (fun t => S.put (t.map f))

lemma move_compat :
    (S.flight I A).Compat (fun t => S.put (t.map f)) := by
  intro t u h x
  change S.put (u.map f) (Tray.pad (t := u) S.pad h x) = _
  rw [← Tray.pad_rename _ f h x, S.put_pad]

lemma move_iso : Isometry (S.move (A := A) f) :=
  (S.port I A).lift_iso (S.move_compat f) (fun _ => S.put_iso _)

lemma move_put (t : Tray S.reg I) (x : X (A ◇ t.reg)) :
    S.move f (S.put t x) = S.put (t.map f) x :=
  (S.port I A).lift_land_iso (S.move_compat f) (fun _ => S.put_iso _) t x

@[fun_prop] lemma continuous_move : Continuous (S.move (A := A) f) := (S.move_iso _).continuous

@[simp] lemma move_base (x : X A) : S.move f (S.base I x) = S.base J x :=
  S.move_put f .nil _

lemma move_refl (x : S.Stack I A) : S.move (.refl I) x = x := by
  refine S.induction (isClosed_eq (by fun_prop) continuous_id) (fun t y => ?_) x
  rw [S.move_put]; exact S.put_congr t.box.map_refl y

lemma move_move (g : Rename J K) (x : S.Stack I A) :
    S.move g (S.move f x) = S.move (f.trans g) x := by
  refine S.induction (isClosed_eq (by fun_prop) (by fun_prop)) (fun t y => ?_) x
  rw [S.move_put, S.move_put, S.move_put]
  exact S.put_congr (t.box.map_map f g) y

end Rename

section Gate

variable (g : A ⇝ B)

def stageGate (t : Tray S.reg I) (x : X (A ◇ t.reg)) : S.Stack I B :=
  S.put t (run (g ⨷ idG) x)

lemma gate_compat : (S.flight I A).Compat (S.stageGate g) := by
  intro t u h x
  change S.put u (run (g ⨷ idG) (Tray.pad S.pad h x)) = _
  rw [← Tray.pad_run, S.put_pad]; rfl

lemma stageGate_iso (t : Tray S.reg I) : Isometry (S.stageGate g t) :=
  (S.put_iso _).comp (isometry_run _)

def gate : S.Stack I A → S.Stack I B := (S.port I A).lift (S.stageGate g)

lemma gate_iso : Isometry (S.gate (I := I) g) :=
  (S.port I A).lift_iso (S.gate_compat g) (S.stageGate_iso g)

@[fun_prop] lemma continuous_gate : Continuous (S.gate (I := I) g) :=
  (S.gate_iso g).continuous

lemma gate_put (t : Tray S.reg I) (x : X (A ◇ t.reg)) :
    S.gate g (S.put t x) = S.put t (run (g ⨷ idG) x) :=
  (S.port I A).lift_land_iso (S.gate_compat g) (S.stageGate_iso g) t x

lemma gate_base (x : X A) : S.gate g (S.base I x) = S.base I (run g x) := by
  simp [base,S.gate_put]

lemma gate_id (x : S.Stack I A) : S.gate idG x = x := by
  refine S.induction (isClosed_eq (by fun_prop) continuous_id) (fun t y => ?_) x
  simp [S.gate_put]

lemma gate_seq (h : B ⇝ C) (x : S.Stack I A) :
    S.gate (g ⨟ h) x = S.gate h (S.gate g x) := by
  refine S.induction (isClosed_eq (by fun_prop) (by fun_prop)) (fun t y => ?_) x
  rw [S.gate_put, S.gate_put, S.gate_put, ← run_seq, par_seq_par, seq_id]

lemma gate_inv (x : S.Stack I A) : S.gate (invG g) (S.gate g x) = x := by
  rw [← S.gate_seq, self_seq_inv, S.gate_id]

end Gate

end Stock

variable {I J K : D → Type 1}

def Separate (f : Rename I K) (g : Rename J K) : Prop :=
  ∀ d i j, f d i ≠ g d j

omit [Coherent R] in
lemma Separate.apart {f : Rename I K} {g : Rename J K} (h : Separate f g)
    {r : D → R} (s : Tray r I) (t : Tray r J) :
    (s.map f).Apart (t.map g) := by
  rw [Tray.Apart, Tray.slots_map, Tray.slots_map, Multiset.disjoint_left]
  intro x a b
  obtain ⟨⟨d,i⟩,_,rfl⟩ := Multiset.mem_map.mp a
  obtain ⟨⟨d',j⟩,_,e⟩ := Multiset.mem_map.mp b
  change (⟨d', g d' j⟩ : Sigma K) = ⟨d, f d i⟩ at e
  obtain ⟨rfl,e⟩ := Sigma.mk.inj e
  exact h _ _ _ (eq_of_heq e.symm)

omit [Coherent R] in
lemma Layout.Turn.weave {r : D → R} {A B C E : R}
    (a : Layout r I A) (b : Layout r I B) (c : Layout r I C) (e : Layout r I E) :
    ((a.pair b).pair (c.pair e)).Turn ((a.pair c).pair (b.pair e)) weaveG :=
  .seq (.inv (.assoc ..)) (.seq (.par (.seq (.assoc ..)
    (.seq (.par (.refl _) (.swap ..)) (.inv (.assoc ..)))) (.refl _)) (.assoc ..))

namespace Stock

variable (S : Stock X D) {A B : R}

lemma put_pair_pad {s s' t t' : Tray S.reg I}
    (h : s.Apart t) (h' : s'.Apart t') (a : s ≤ s') (b : t ≤ t')
    (x : X (A ◇ s.reg)) (y : X (B ◇ t.reg)) :
    S.put (s'.pair t' h') (run weaveG (Tray.pad S.pad a x ⊠ Tray.pad S.pad b y)) =
    S.put (s.pair t h) (run weaveG (x ⊠ y)) := by
  obtain ⟨p⟩ := Tray.ramp_exists a
  obtain ⟨q⟩ := Tray.ramp_exists b
  let r : Tray.Ramp (s.pair t h) (s'.pair t' h') := {
    reg := p.reg ◇ q.reg
    more := p.more.pair q.more
    gate := weaveG ⨟ p.gate ⨷ q.gate
    turn := (Layout.Turn.weave ..).seq (p.turn.par q.turn) }
  rw [← S.put_pad r.le]
  rw [p.pad_eq, q.pad_eq, r.pad_eq]
  apply congrArg
  dsimp only [r]
  rw [Layout.patch]
  unfold weaveG wakeG
  circuit

section Tensor

variable {f : Rename I K} {g : Rename J K} (h : Separate f g)

abbrev together (s : Tray S.reg I) (t : Tray S.reg J) : Tray S.reg K :=
  (s.map f).pair (t.map g) (h.apart s t)

def stageTensor (p : Tray S.reg I × Tray S.reg J)
    (v : X (A ◇ p.1.reg) × X (B ◇ p.2.reg)) : S.Stack K (A ◇ B) :=
  S.put (S.together h p.1 p.2) (run weaveG (v.1 ⊠ v.2))

lemma tensor_compat :
    ((S.flight I A).times (S.flight J B)).Compat (S.stageTensor h) := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ ⟨a,b⟩ ⟨x,y⟩
  change S.put (S.together h s' t') (run weaveG (Tray.pad (t := s') S.pad a x ⊠
    Tray.pad (t := t') S.pad b y)) = _
  rw [← Tray.pad_rename _ f a x, ← Tray.pad_rename _ g b y]
  exact S.put_pair_pad (h.apart s t) (h.apart s' t')
    (Tray.map_le f a) (Tray.map_le g b) x y

lemma lipschitz_stageTensor (p) : LipschitzWith 2 (S.stageTensor (A := A) (B := B) h p) := by
  refine LipschitzWith.of_dist_le_mul (fun v w => ?_)
  unfold stageTensor
  rw [(S.put_iso _).dist_eq, dist_run, NNReal.coe_ofNat, two_mul]
  -- As in Circuit.IsometricGates, continuous_pack
  exact (dist_pack_le ..).trans (add_le_add (le_max_left _ _) (le_max_right _ _))

/-- Tensor into disjoint supplies. -/
def tensor (x : S.Stack I A) (y : S.Stack J B) : S.Stack K (A ◇ B) :=
  ((S.port I A).times (S.port J B)).lift (S.stageTensor h) (x, y)

local instance prodDirected (α β : Type*) [Preorder α] [Preorder β]
    [IsDirectedOrder α] [IsDirectedOrder β] : IsDirectedOrder (α × β) where
  directed p q := by
    obtain ⟨a,l,r⟩ := exists_ge_ge p.1 q.1
    obtain ⟨b,l',r'⟩ := exists_ge_ge p.2 q.2
    exact ⟨(a,b),⟨l,l'⟩,r,r'⟩

@[fun_prop] lemma continuous_tensor :
    Continuous (Function.uncurry (S.tensor (A := A) (B := B) h)) :=
  (((S.port I A).times (S.port J B)).lipschitz_lift
    (S.tensor_compat h) (S.lipschitz_stageTensor h)).continuous

lemma tensor_put (s : Tray S.reg I) (t : Tray S.reg J)
    (x : X (A ◇ s.reg)) (y : X (B ◇ t.reg)) :
    S.tensor h (S.put s x) (S.put t y) =
      S.put (S.together h s t) (run weaveG (x ⊠ y)) :=
  ((S.port I A).times (S.port J B)).lift_land
    (S.tensor_compat h) (S.lipschitz_stageTensor h) (s,t) (x,y)

lemma tensor_base (x : X A) (y : X B) :
    S.tensor h (S.base I x) (S.base J y) = S.base K (x ⊠ y) := by
  rw [S.base_eq (S.together h .nil .nil) (x ⊠ y), base, base, S.tensor_put]
  apply congrArg
  change run weaveG ((x ⊠ vac) ⊠ y ⊠ vac) = (x ⊠ y) ⊠ vac ⊠ vac
  unfold weaveG wakeG
  circuit

lemma iso_tensor_left (x : S.Stack I A) : Isometry (S.tensor (B := B) h x) := by
  refine .of_dist_eq (fun y z => ?_)
  refine S.induction (isClosed_eq (by fun_prop) continuous_const) ?_ x
  intro t x
  refine (S.port J B).induction₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ y z
  intro s v w
  rw [S.tensor_put, S.tensor_put, (S.put_iso _).dist_eq, dist_run, dist_pack_left,
    (S.put_iso _).dist_eq]

lemma iso_tensor_right (x : S.Stack J B) : Isometry (fun y : S.Stack I A => S.tensor h y x) := by
  refine .of_dist_eq (fun y z => ?_)
  refine S.induction (isClosed_eq (by fun_prop) continuous_const) ?_ x
  intro t x
  refine (S.port I A).induction₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ y z
  intro s v w
  rw [S.tensor_put, S.tensor_put, (S.put_iso _).dist_eq, dist_run, dist_pack_right,
    (S.put_iso _).dist_eq]

end Tensor

end Stock

section

-- As in Schanuel.Microstates.Convexity, wMap_pack_right.
lemma wFixed {Y Z T : Type*} [MetricSpace Y] [MetricSpace Z] [MetricSpace T]
    [WSpace Y] [WSpace Z] [WSpace T] {f : Y → Z → T} (hf : WMap₂ f) (z : Z) :
    WMap (fun y => f y z) where
  continuous := hf.continuous.comp (continuous_id.prodMk continuous_const)
  map u v h := by simpa using hf.map u (ContinuousMap.const _ z) v h

namespace Stock
variable [∀ A, Space (X A)] [∀ A, WSpace (X A)] [PreservesInterpolation X] (S : Stock X D)
  {A B : R}

omit [∀ A, Space (X A)] in
lemma flight_w : (S.flight I A).W := by
  intro s t h
  let r := Tray.ramp h
  exact (PreservesInterpolation.wMap_run (assocG ⨟ idG ⨷ r.gate)).comp
    (wFixed PreservesInterpolation.wMap_pack (r.more.patch S.pad))

instance : WSpace (S.Stack I A) := ((S.port I A).existsW S.flight_w).choose

lemma w_put (t : Tray S.reg I) : WMap (S.put (A := A) t) :=
  ((S.port I A).existsW S.flight_w).choose_spec t

instance [∀ A, DiskSpace (X A)] : DiskSpace (S.Stack I A) := (S.port I A).disk S.w_put

lemma w_base : WMap (S.base (A := A) I) :=
  (S.w_put .nil).comp (wFixed PreservesInterpolation.wMap_pack vac)

lemma w_move (f : Rename I J) : WMap (S.move (A := A) f) := by
  refine (S.port I A).wMap S.w_put (S.continuous_move f) (fun t => ?_)
  rw [show (S.move f) ∘ ((S.port I A) t) = S.put (t.map f) from funext (S.move_put f t)]
  exact S.w_put _

lemma w_gate (g : A ⇝ B) : WMap (S.gate (I := I) g) := by
  refine (S.port I A).wMap S.w_put (S.continuous_gate g) (fun t => ?_)
  rw [show S.gate g ∘ ((S.port I A) t) = S.put t ∘ run (g ⨷ idG) from
    funext (S.gate_put g t)]
  exact (S.w_put _).comp (PreservesInterpolation.wMap_run _)

lemma w_tensor {f : Rename I K} {g : Rename J K} (h : Separate f g) :
    WMap₂ (S.tensor (A := A) (B := B) h) := by
  refine (S.port I A).wMap₂ S.w_put (S.port J B) S.w_put (S.continuous_tensor h) ?_
  intro s t
  have r := (S.w_put (A := A ◇ B) (S.together h s t)).comp
    (PreservesInterpolation.wMap_run (weaveG (A := A) (B := s.reg) (C := B) (D := t.reg)))
  refine ⟨(S.continuous_tensor h).comp
    (((S.put_iso _).continuous.comp continuous_fst).prodMk
      ((S.put_iso _).continuous.comp continuous_snd)), ?_⟩
  intro u v w e
  let p : C(Circle,X ((A ◇ s.reg) ◇ B ◇ t.reg)) :=
    ⟨_, continuous_pack.comp (u.continuous.prodMk v.continuous)⟩
  rw [S.tensor_put, PreservesInterpolation.wMap_pack.map u v p (fun _ => rfl)]
  exact r.map p w (fun z => (S.tensor_put h s t (u z) (v z)).symm.trans (e z))

end Stock
end

namespace Rename

/-- A finite permutation (automatically only between slots of the same type). -/
def FinPerm (f : Rename I I) : Prop :=
  (∀ d, Function.Surjective (f d)) ∧ {x | f.onSlots x ≠ x}.Finite

lemma FinPerm.trans {f g : Rename I I} (hf : FinPerm f) (hg : FinPerm g) :
    FinPerm (f.trans g) := by
  refine ⟨fun d => (hg.1 d).comp (hf.1 d), (hf.2.union hg.2).subset ?_⟩
  intro x hx
  change g.onSlots (f.onSlots x) ≠ x at hx
  by_cases h : f.onSlots x = x
  · rw [h] at hx; exact .inr hx
  · exact .inl h

lemma swap {d : D} (i j : I d) :
    ∃ f : Rename I I, FinPerm f ∧ f.onSlots ⟨d,i⟩ = ⟨d,j⟩ ∧
      ∀ x, x ≠ ⟨d,i⟩ → x ≠ ⟨d,j⟩ → f.onSlots x = x := by
  classical
  let e := Function.update (fun b => Equiv.refl (I b)) d (Equiv.swap i j)
  let f : Rename I I := fun b => (e b).toEmbedding
  have h : ∀ x, x ≠ ⟨d,i⟩ → x ≠ ⟨d,j⟩ → f.onSlots x = x := by
    rintro ⟨b,k⟩ hi hj
    change (⟨b,e b k⟩ : Sigma I) = _
    unfold e
    by_cases hd : b = d
    · subst b
      rw [Function.update_self, Equiv.swap_apply_of_ne_of_ne
        (fun s => hi (by rw [s])) (fun s => hj (by rw [s]))]
    · rw [Function.update_of_ne hd]; rfl
  refine ⟨f, ⟨fun b => (e b).surjective, ?_⟩, ?_, h⟩
  · refine (Set.toFinite ({⟨d,i⟩, ⟨d,j⟩} : Set (Sigma I))).subset ?_
    intro x hx
    by_contra hn
    exact hx (h x (fun a => hn (.inl a)) (fun b => hn (.inr b)))
  · change (⟨d,e d i⟩ : Sigma I) = _
    simp [e]

lemma fresh [∀ d, Infinite (I d)] (m n : Multiset (Sigma I)) :
    ∃ f : Rename I I, FinPerm f ∧ ∀ x ∈ m, f.onSlots x ∉ n := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨.refl _, ⟨fun d => Function.surjective_id, ?_⟩, by simp⟩
    change {x : Sigma I | x ≠ x}.Finite
    simp
  | cons x m ih =>
    obtain ⟨f,a,b⟩ := ih
    obtain ⟨d,i⟩ := x
    obtain ⟨j,hj⟩ := ((n.finite_toSet.union (m.finite_toSet.image f.onSlots)).preimage
      (sigma_mk_injective (i := d)).injOn).exists_notMem
    have fresh : (⟨d,j⟩ : Sigma I) ∉ n := fun h => hj (.inl h)
    obtain ⟨g,c,e,h⟩ := swap (f d i) j
    refine ⟨f.trans g,a.trans c,fun x hx => ?_⟩
    change g.onSlots (f.onSlots x) ∉ n
    by_cases r : f.onSlots x = ⟨d, f d i⟩
    · rw [r,e]; exact fresh
    · have xm := (Multiset.mem_cons.mp hx).resolve_left (by rintro rfl; exact r rfl)
      rw [h _ r (fun s => hj (.inr ⟨x,xm,s⟩))]
      exact b x xm

end Rename

namespace Stock

variable (S : Stock X D) {A : R}

/-- Invariance under every finite permutation of like slots. -/
def Fixed (x : S.Stack I A) : Prop :=
  ∀ f : Rename I I, f.FinPerm → S.move f x = x

lemma fixed_base (x : X A) : S.Fixed (S.base I x) := fun _ _ => S.move_base ..

/-- Saturation at the active register, only for layout baths with their
prescribed background. Here `I` needn't contain all slot types. -/
def Splits (I : D → Type 1) (A : R) : Prop :=
  ∀ t : Tray S.reg I, ∀ x : X (A ◇ t.reg),
    let b := t.box.patch S.pad
    ∃ z : X A, dist x (z ⊠ b) ≤ dist (x ⊠ b) (run wakeG (x ⊠ b))

omit [Coherent R] [IsometricGates X] in
lemma splits [Saturated X] : S.Splits I A := fun _ x => Saturated.split x _

lemma dist_fresh (t : Tray S.reg I) (x : X (A ◇ t.reg)) (f : Rename I I)
    (h : t.Apart (t.map f)) :
    dist (S.put t x) (S.move f (S.put t x)) =
      dist (x ⊠ t.box.patch S.pad) (run wakeG (x ⊠ t.box.patch S.pad)) := by
  rw [S.move_put, ← S.put_pad (Tray.left_le_pair h), ← S.put_pad (Tray.right_le_pair h),
    (S.put_iso _).dist_eq, Tray.pad_pair, Tray.pad_pair_right]
  change dist (run assocG (x ⊠ (t.box.map f).patch S.pad)) _ = _
  rw [Layout.patch_map, ← dist_run (invG assocG), run_inv]
  simp only [wakeG, run_seq]

/-- Under saturation, passing to fixed states adds nothing at all. -/
lemma fixed_iff [∀ d, Infinite (I d)] [CompleteSpace (X A)]
    (split : S.Splits I A) (u : S.Stack I A) :
    S.Fixed u ↔ ∃ x, S.base I x = u := by
  refine ⟨fun h => ?_, by rintro ⟨x,rfl⟩; exact S.fixed_base x⟩
  refine S.base_iso.isClosedEmbedding.isClosed_range.closure_subset (Metric.mem_closure_iff.mpr (fun ε pos => ?_))
  obtain ⟨t,x,near⟩ := (S.port I A).approx u (show 0 < ε / 3 by positivity)
  change dist u (S.put t x) < _ at near
  obtain ⟨f,p,hf⟩ := Rename.fresh t.slots t.slots
  have dis : t.Apart (t.map f) := by
    rw [Tray.Apart, Tray.slots_map, disjoint_comm, Multiset.disjoint_left]
    intro y hy
    obtain ⟨y,mem,rfl⟩ := Multiset.mem_map.mp hy
    exact hf y mem
  obtain ⟨z,e⟩ := split t x
  refine ⟨_, ⟨z,rfl⟩, (dist_triangle u (S.put t x) _).trans_lt ?_⟩
  rw [S.base_eq t, (S.put_iso _).dist_eq]
  rw [← S.dist_fresh t x f dis] at e
  have near' : dist u (S.move f (S.put t x)) < ε / 3 := by
    rw [← h f p, (S.move_iso f).dist_eq]; exact near
  have tri := dist_triangle (S.put t x) u (S.move f (S.put t x))
  rw [dist_comm (S.put t x) u] at tri
  linarith

/-- Even for a more stringent choice of finite-stage states, any closure point
is already obtained using countably many slots. -/
lemma countable_use (good : ∀ t : Tray S.reg I, X (A ◇ t.reg) → Prop)
    (u : S.Stack I A)
    (hu : u ∈ closure {v | ∃ t x, good t x ∧ S.put t x = v}) :
    ∃ s : Set (Sigma I), s.Countable ∧
      u ∈ closure {v | ∃ t x, good t x ∧ (∀ i ∈ t.slots, i ∈ s) ∧ S.put t x = v} := by
  obtain ⟨v,h,e⟩ := mem_closure_iff_seq_limit.mp hu
  change ∀ n, ∃ t x, good t x ∧ S.put t x = v n at h
  choose t x hx eq using h
  exact ⟨⋃ n, {i | i ∈ (t n).slots},
    Set.countable_iUnion (fun n => (t n).slots.finite_toSet.countable),
    mem_closure_iff_seq_limit.mpr
      ⟨v, fun n => ⟨_,_,hx n,fun _ h => Set.mem_iUnion.mpr ⟨n,h⟩, eq n⟩, e⟩⟩

end Stock
end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
