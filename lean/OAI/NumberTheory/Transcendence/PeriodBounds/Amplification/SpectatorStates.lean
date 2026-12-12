module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Catalog
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.IsometricEmbeddings

/-!
# PreLoft: admitting states with spectator baths before replication

Like Gallery, in the generality of a WireEmbedding; multiple padding
states even within one register. This time we can work via *stacks*,
and take an intersection: the new states on A in the wider system
that are in the stack of the narrower one. Convenient e.g. for W.

Also definitions `Covers`, `Plenty`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit

variable {R D : Type 1} [GateSystem R] {A B : R}

section Cover

/-- Local form of saturation at bath B. -/
def Covers (X : R → Type*) [∀ A, MetricSpace (X A)] [Wires X] (B : R) : Prop :=
  ∀ {A} (x : X (A ◇ B)) (b : X B),
    ∃ z : X A, dist x (z ⊠ b) ≤ dist (x ⊠ b) (run wakeG (x ⊠ b))

/-- Coverage on a mask, still for arbitrary active register. -/
def Covered (X : R → Type*) [∀ A, MetricSpace (X A)] [Wires X] (M : Mask R) : Prop :=
  ∀ {B}, M.ok B → Covers X B

variable {X : R → Type*} [∀ A, MetricSpace (X A)] [Wires X]

lemma Covered.all [Saturated X] (M : Mask R) : Covered X M :=
  fun _ => Saturated.split

lemma Covered.saturated (M : Mask R) (h : Covered X M) (ok : ∀ B, M.ok B) :
    Saturated X := ⟨fun {_ B} => h (ok B)⟩

lemma Covered.deck {M : Mask R} (h : Covered X M) :
    Saturated (Deck.troupe M X) where
  split {A B} := h B.ok (A := A.val)

lemma Covered.splits {M : Mask R} (h : Covered X M)
    (S : Stock X D) (ok : ∀ d, M.ok (S.reg d)) (I : D → Type 1) (A : R) :
    S.Splits I A := by
  intro t x
  have : (generated S.reg).ok t.reg := t.box.generates
  exact h ((generated_le ok) this) x _

end Cover

/-- Each slot kind has either an infinite supply, or none whatsoever. -/
def Plenty (I : D → Type 1) : Prop := ∀ d, I d → Infinite (I d)

lemma plenty (I : D → Type 1) [∀ d, Infinite (I d)] : Plenty I :=
  fun _ _ => inferInstance

-- Iteration on the CenterProof.split lemma; this time needed also
-- with empty kinds. CenterProof is solution (non-statement).
lemma Plenty.split {I : D → Type 1} (h : Plenty I) :
    ∃ f g : Rename I I, Separate f g := by
  have ex (d) : Nonempty ((I d ⊕ I d) ≃ I d) := by
    rcases isEmpty_or_nonempty (I d) with emp|⟨⟨i⟩⟩
    · exact ⟨Equiv.equivOfIsEmpty _ _⟩
    have := h d i
    exact Cardinal.eq.mp (by simp)
  let e d := Classical.choice (ex d)
  refine ⟨fun d => Function.Embedding.inl.trans (e d).toEmbedding,
    fun d => Function.Embedding.inr.trans (e d).toEmbedding,
    fun d _ _ eq => ?_⟩
  cases (e d).injective eq

/-- Countably infinite choices. -/
abbrev heap (D : Type 1) : D → Type 1 := fun _ => ULift ℕ

variable {X Y : R → Type*} [∀ A, MetricSpace (X A)] [Wires X]
  [∀ A, MetricSpace (Y A)] [Wires Y]

namespace Stock
variable (S : Stock X D) (f : WireEmbedding X Y) {I : D → Type 1}

abbrev along : Stock Y D := ⟨S.reg, fun d => f.send (S.pad d)⟩

lemma send_patch (m : Layout S.reg I A) :
    f.send (m.patch S.pad) = m.patch (S.along f).pad := by
  induction m with
  | nil => exact f.send_vac
  | one => rfl
  | pair _ _ p q => rw [Layout.patch, Layout.patch, f.send_pack, p, q]

variable [Coherent R] [IsometricGates X] [IsometricGates Y]

abbrev arrive (t : Tray S.reg I) (x : X (A ◇ t.reg)) : (S.along f).Stack I A :=
  (S.along f).put t (f.send x)

omit [IsometricGates X] in
lemma arrive_iso (t : Tray S.reg I) : Isometry (S.arrive (A := A) f t) :=
  ((S.along f).put_iso _).comp f.isometry_send

lemma arrive_compat : (S.flight I A).Compat (S.arrive f) := by
  -- As in Stock.narrow.
  intro t u h x
  obtain ⟨r⟩ := Tray.ramp_exists h
  change (S.along f).put u (f.send (Tray.pad S.pad h x)) = (S.along f).put t (f.send x)
  rw [← (S.along f).put_pad h, r.pad_eq, r.pad_eq, f.send_run, f.send_pack, send_patch]

def chute : S.Stack I A → (S.along f).Stack I A :=
  (S.port I A).lift (S.arrive f)

lemma chute_iso : Isometry (S.chute (A := A) (I := I) f) :=
  (S.port I A).lift_iso (S.arrive_compat f) (S.arrive_iso f)

@[fun_prop] lemma continuous_chute : Continuous (S.chute (A := A) (I := I) f) :=
  (S.chute_iso f).continuous

lemma chute_put (t : Tray S.reg I) (x : X (A ◇ t.reg)) :
    S.chute f (S.put t x) = (S.along f).put t (f.send x) :=
  (S.port I A).lift_land_iso (S.arrive_compat f) (S.arrive_iso f) t x

lemma chute_base (x : X A) :
    S.chute f (S.base I x) = (S.along f).base I (f.send x) := by
  rw [S.base_eq (.nil), chute_put, f.send_pack, send_patch, (S.along f).base_eq (.nil)]

lemma chute_gate (g : A ⇝ B) (x : S.Stack I A) :
    S.chute f (S.gate g x) = (S.along f).gate g (S.chute f x) := by
  refine S.induction (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ _ => ?_) x
  rw [gate_put, chute_put, chute_put, gate_put, f.send_run]

lemma chute_tensor {J K : D → Type 1} {r : Rename I K} {s : Rename J K} (h : Separate r s)
    (x : S.Stack I A) (y : S.Stack J B) :
    S.chute f (S.tensor h x y) = (S.along f).tensor h (S.chute f x) (S.chute f y) := by
  refine S.induction (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ _ => ?_) x
  refine S.induction (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ _ => ?_) y
  rw [tensor_put, chute_put, chute_put, chute_put, tensor_put, f.send_run, f.send_pack]

lemma chute_W [∀ A, Space (X A)] [∀ A, Space (Y A)]
    [∀ A, WSpace (X A)] [∀ A, WSpace (Y A)] [PreservesInterpolation X] [PreservesInterpolation Y]
    (h : f.PreservesMeans) : WMap (S.chute (A := A) (I := I) f) := by
  refine (S.port I A).wMap S.w_put (by fun_prop) (fun t => ?_)
  rw [show (S.chute f) ∘ ((S.port I A) t) = ((S.along f).put t) ∘ f.send from
    funext (S.chute_put f t)]
  exact ((S.along f).w_put t).comp h

def dorm (A : R) : Set (Y A) :=
  (S.along f).base (heap D) ⁻¹' Set.range (S.chute f)

lemma dorm_closed (A : R) : IsClosed (S.dorm f A) :=
  (S.chute_iso f).isClosedEmbedding.isClosed_range.preimage (S.along f).base_iso.continuous

lemma dorm_send (x : X A) : f.send x ∈ S.dorm f A :=
  ⟨_,S.chute_base f x⟩

lemma mem_dorm (y : Y A) : y ∈ S.dorm f A ↔
    ∀ ε > 0, ∃ t : Tray S.reg (heap D), ∃ x : X (A ◇ t.reg),
      dist (y ⊠ f.send (t.box.patch S.pad)) (f.send x) < ε := by
  constructor
  · rintro ⟨a,e⟩ ε he
    obtain ⟨t,x,h⟩ := (S.port _ _).approx a he
    change dist a (S.put t x) < ε at h
    rw [← (S.chute_iso f).dist_eq, e, S.chute_put, (S.along f).base_eq t,
      ((S.along f).put_iso _).dist_eq] at h
    exact ⟨t,x,by rwa [send_patch]⟩
  · intro h
    refine (S.chute_iso f).isClosedEmbedding.isClosed_range.closure_subset
      (Metric.mem_closure_iff.mpr fun ε he => ?_)
    obtain ⟨t,x,d⟩ := h ε he
    refine ⟨_,⟨_,S.chute_put f t x⟩,?_⟩
    rw [(S.along f).base_eq t, ((S.along f).put_iso _).dist_eq]
    rwa [send_patch] at d

def dorms : Subfamily Y where
  carrier := S.dorm f
  pack_mem := by
    rintro A B x y ⟨a,e⟩ ⟨b,d⟩
    obtain ⟨_,_,h⟩ := (plenty (heap D)).split
    exact ⟨S.tensor h a b, by rw [chute_tensor, e, d, (S.along f).tensor_base]⟩
  run_mem := by
    rintro A B g x ⟨a,e⟩
    exact ⟨S.gate g a, by rw [chute_gate, e, (S.along f).gate_base]⟩
  vac_mem := f.send_vac ▸ S.dorm_send f vac

/-- With spectator admission, before replication. -/
abbrev PreLoft := (S.dorms f).obj

def enter : WireEmbedding X (S.PreLoft f) where
  send x := ⟨_,S.dorm_send f x⟩
  send_vac := Subtype.ext f.send_vac
  send_run g x := Subtype.ext (f.send_run g x)
  send_pack x y := Subtype.ext (f.send_pack x y)
  dist_send := f.dist_send

def leave : WireEmbedding (S.PreLoft f) Y where
  send x := x.1
  send_vac := rfl
  send_run _ _ := rfl
  send_pack _ _ := rfl
  dist_send _ _ := rfl

lemma leave_enter (x : X A) : (S.leave f).send ((S.enter f).send x) = f.send x :=
  rfl

def wider : Enlargement X (S.PreLoft f) :=
  { S.enter f with
    dense := by
      intro A y ε he
      obtain ⟨t,x,hx⟩ := (S.mem_dorm f y.1).mp y.2 ε he
      exact ⟨_,_,_,hx⟩ }

/- Tray instances on the unfolded PreLoft. -/

instance [Nonempty (X A)] : Nonempty ((S.dorms f).obj A) :=
  Nonempty.map (S.enter f).send (by infer_instance)

instance [CompleteSpace (Y A)] : CompleteSpace ((S.dorms f).obj A) :=
  (S.dorm_closed f A).completeSpace_coe

variable [∀ A, Space (X A)] [∀ A, Space (Y A)]

lemma dorm_geo (A : R) : Geoconvex (S.dorm f A) := by
  intro x hx y hy t
  change (S.along f).base _ (chord x y t) ∈ Set.range (S.chute f)
  rw [(S.along f).base_iso.map_chord]
  exact Geoconvex.range_iso (S.chute_iso f) hx hy t

instance : Space ((S.dorms f).obj A) :=
  (S.dorm_geo f A).space

variable [∀ A, WSpace (X A)] [∀ A, WSpace (Y A)] [PreservesInterpolation X] [PreservesInterpolation Y]

lemma dorm_w (drip : f.PreservesMeans) (A : R) : WClosed (S.dorm f A) := by
  intro u hu
  let v : C(Circle, (S.along f).Stack (heap D) A) :=
    ⟨_,(S.along f).base_iso.continuous.comp u.continuous⟩
  have hv (z) : v z ∈ Set.range (S.chute f) := hu z
  choose w eq using hv
  have cw : Continuous w := by
    apply (S.chute_iso f).isEmbedding.isInducing.continuous_iff.mpr
    exact (show (S.chute f) ∘ w = v from funext eq) ▸ v.continuous
  exact ⟨wCenter ⟨w,cw⟩, ((S.chute_W f drip).map _ v eq).trans
    ((S.along f).w_base.map u v (fun _ => rfl)).symm⟩

/-- Local instance to use for the W structure on PreLoft. -/
lemma round (drip : f.PreservesMeans) : Subfamily.Round (S.dorms f) where
  closed := S.dorm_closed f
  geo := S.dorm_geo f
  wet := S.dorm_w f drip

lemma drip_both (drip : f.PreservesMeans) :
    letI := S.round f drip
    (S.enter f).PreservesMeans ∧ (S.leave f).PreservesMeans := by
  let := S.round f drip
  refine ⟨fun {A} => ⟨(S.enter f).continuous_send,?_⟩, fun {_} => Subfamily.wMap_val⟩
  intro u v h
  exact Subtype.ext (drip.map u (Subfamily.loopMap v)
    fun z => congrArg (S.leave f).send (h z))

end Stock

namespace Stock

variable (S : Stock X D)

/-- Spectator registers: including pieces, up to gate. -/
def allows : Mask R where
  ok A := ∃ C, Generates S.reg C ∧ ∃ B, Nonempty (A ◇ B ⇝ C)
  unit := ⟨_, .unit, _, ⟨rightG⟩⟩
  pair := by
    rintro _ _ ⟨_,a,R',⟨g⟩⟩ ⟨_,b,T,⟨h⟩⟩
    exact ⟨_, .pair a b, R' ◇ T, ⟨weaveG ⨟ g ⨷ h⟩⟩

omit [∀ A, MetricSpace (X A)] [Wires X]

lemma allows_slot (d : D) : S.allows.ok (S.reg d) :=
  ⟨_, .one d, _, ⟨rightG⟩⟩

lemma allows_gate (g : A ⇝ B) (h : S.allows.ok A) : S.allows.ok B := by
  obtain ⟨_,a,T,⟨f⟩⟩ := h
  exact ⟨_,a,T,⟨invG g ⨷ idG ⨟ f⟩⟩

lemma allows_left (h : S.allows.ok (A ◇ B)) : S.allows.ok A := by
  obtain ⟨_,a,T,⟨f⟩⟩ := h
  exact ⟨_,a,B ◇ T,⟨invG assocG ⨟ f⟩⟩

end Stock

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
