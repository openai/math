module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusTake

/-!
# Split gate

We use the product over all payloads at once to give a compact proof
of existence of a *static* gate realizing any splitting. No claim
of uniqueness required. This ensures that the splitting is physical
and works for every evaluation, and hides the reindexing details.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab
variable {K : LabelKit}

namespace Weaver

variable {D : Lab K → Type*} (G : Weaver D)
variable {I : Type*} {X : I → Lab K → Type*} (W : ∀ i, Weaver (X i))

def blur {A} (x : D A) := G.tile (fun t : Empty => t.elim) x

lemma blur_mul {A B} (x : D A) (y : D B) :
    G.blur (G.mul x y) = G.blur x * G.blur y := by
  unfold blur; rw [tile_mul]; congr 1; ext t; cases t

lemma blur_weave {A} {α : Type*} [Fintype α] {f : α → Lab K} (p : Parts A f)
    (x : ∀ i, D (f i)) : G.blur (G.weave p x) = ∏ i, G.blur (x i) := by
  unfold blur; rw [tile_weave]; apply Finset.prod_congr rfl
  intro i _; congr 1; ext t; cases t

lemma blur_tuck {α : Type} {f : α → Lab K} (x : ∀ i, D (f i)) (s : Finset α) :
    G.blur (G.tuck x s) = ∏ i ∈ s, G.blur (x i) := by
  rw [tuck, blur_weave, ← Finset.prod_attach s]; rfl

def pi : Weaver (fun A => ∀ i, X i A) where
  act e x i := (W i).act e (x i)
  unit i := (W i).unit
  mul x y i := (W i).mul (x i) (y i)
  act_refl _ := funext fun i => (W i).act_refl _
  act_trans _ _ _ := funext fun i => (W i).act_trans ..
  act_prod _ _ _ _ := funext fun i => (W i).act_prod ..
  act_assoc _ _ _ := funext fun i => (W i).act_assoc ..
  act_swap _ _ := funext fun i => (W i).act_swap ..
  act_unit _ := funext fun i => (W i).act_unit ..

lemma pi_weave {A} {α : Type*} [Fintype α] {f : α → Lab K} (p : Parts A f)
    (x : ∀ a i, X i (f a)) (i) :
    (pi W).weave p x i = (W i).weave p (fun a => x a i) :=
  weave_map (pi W) (W i) (fun z => z i)
    rfl (fun _ _ => rfl) (fun _ _ => rfl) p x

lemma pi_tuck {α : Type} {f : α → Lab K}
    (x : ∀ a i, X i (f a)) (s : Finset α) (i) :
    (pi W).tuck x s i = (W i).tuck (fun a => x a i) s := pi_weave ..

def pack {A} (x : ∀ i, X i A) := (pi W).blur x

lemma pack_eq {A B} (x : ∀ i, X i A) (y : ∀ i, X i B) :
    pack W x = pack W y ↔ ∃ e : Gate A B, ∀ i, (W i).act e (x i) = y i := by
  rw [pack, pack, blur, blur, tile_eq_tile]
  exact ⟨fun ⟨e,_,h⟩ => ⟨e,congrFun h⟩,
    fun ⟨e,h⟩ => ⟨e,fun t => t.elim, funext h⟩⟩

lemma pack_mul {A B} (x : ∀ i, X i A) (y : ∀ i, X i B) :
    pack W (fun i => (W i).mul (x i) (y i)) = pack W x * pack W y :=
  (pi W).blur_mul x y

lemma pack_weave {A} {α : Type*} [Fintype α] {f : α → Lab K} (p : Parts A f)
    (x : ∀ i a, X i (f a)) :
    pack W (fun i => (W i).weave p (x i)) = ∏ a, pack W (fun i => x i a) := by
  refine Eq.trans ?_ ((pi W).blur_weave p (fun a i => x i a))
  exact congrArg _ (funext fun i => (pi_weave W p (fun a i => x i a) i).symm)

lemma pack_tuck {α : Type} {f : α → Lab K}
    (x : ∀ i a, X i (f a)) (s : Finset α) :
    pack W (fun i => (W i).tuck (x i) s) = ∏ a ∈ s, pack W (fun i => x i a) := by
  simp only [tuck]; rw [pack_weave, ← Finset.prod_attach s]; rfl

end Weaver

namespace Take

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable (R : RateAtlas K) (h : Chassis c) (x : Badge → Chip)

abbrev panel (k : MicroLens) (P : Reserve) (A : Badges) : Lab K :=
  h.cloth R x k.layer P (A.withZoom k.zoom)

/-- Abstract payload to route. -/
structure Stream where
  X : Lab K → Type
  W : Weaver X
  piece (b : Badge) (m : Micro) (j : m.Leaf) : X (h.leafLab R (x b) m j)

section
variable {R h x} (d : Stream R h x)

def Stream.report (A : Badges) (k : MicroLens) (P : Reserve) :
    d.X (panel R h x k P A) :=
  d.W.tuck (f := h.brocade R x k.layer P)
    (fun i => d.W.tuck (d.piece i.1 (k.layer i)) ((P.bits i.1).leaves _))
    (A.withZoom k.zoom)

def Stream.clip (T : Take) (m : Micro) :
    d.X ((T.stock x m).lab R h) :=
  d.W.weave ((T.stock x m).parts R h)
    (fun a => d.piece a.1 m (some a.2))

end

variable {T : Take} {A : Badges} {P Q : Reserve}
variable {k : MicroLens} {m : Micro} (sp : T.Splits A P Q) (u : T.Uniform k m)
include sp u

set_option backward.isDefEq.respectTransparency.types false in
lemma Splits.hasGate :
    ∃ e, ∀ d : Stream R h x,
      d.W.act e (d.W.mul (d.clip T m) (d.report A k Q)) = d.report A k P := by
  apply (Weaver.pack_eq Stream.W (fun d => d.W.mul _ _) _).mp
  rw [Weaver.pack_mul]
  simp only [Stream.clip, Stream.report, Weaver.pack_weave, Weaver.pack_tuck]
  simp only [Badges.withZoom, Finset.prod_image (show Set.InjOn (fun b => (b,k.zoom b)) (A : Set Badge) from
    fun _ _ _ _ h => congrArg Prod.fst h)]
  exact (sp.prod (fun b m j =>
    Weaver.pack Stream.W (fun d : Stream R h x => d.piece b m j)) u).symm

def Splits.gate (sp : T.Splits A P Q) (u : T.Uniform k m) :
    Gate (((T.stock x m).lab R h).prod (panel R h x k Q A)) (panel R h x k P A) :=
  (sp.hasGate R h x u).choose

def Splits.flip (sp : T.Splits A P Q) (u : T.Uniform k m) :
    Gate ((panel R h x k Q A).prod ((T.stock x m).lab R h)) (panel R h x k P A) :=
  (Gate.swap _ _).trans (sp.gate R h x u)

variable {R h x}

lemma Splits.act (d : Stream R h x) :
    d.W.act (sp.gate R h x u) (d.W.mul (d.clip T m) (d.report A k Q)) = d.report A k P :=
  (sp.hasGate R h x u).choose_spec d

end Take

variable {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  (D : Vox R p C)

namespace Take

variable {A : Badges} (x : Badge → Chip) {k : MicroLens}
variable {v : Venue l y} {Z} (s : Schedule S.clock) (X : v.Pose Z)

def audible : Stream R S.chassis x where
  X := D.cuts
  W := D.weave
  piece b m j :=
    if hb : b.slot ∈ Z then D.leaf (x b) (X.songs s b hb m j) (m.fee (s.score b) j) else ⊥

lemma audible_report (P : Reserve) (slots : ∀ b ∈ A, b.slot ∈ Z) :
    (audible D x s X).report A k P =
      D.panelCut x k.layer P s X (A.withZoom k.zoom) := by
  unfold Stream.report Vox.panelCut
  refine D.weave.tuck_congr _ _ _ ?_
  intro i hi
  have hm := slots _ (Badges.mem_withZoom.mp hi).1
  rw [D.signalCut_eq _ _ _ _ _ _ hm, Vox.chip]
  refine D.weave.tuck_congr _ _ _ (fun j _ => ?_)
  exact dite_eq_left hm

variable {T : Take} {P Q : Reserve} {m : Micro}

lemma audible_clip (slots : ∀ b ∈ T.badges, b.slot ∈ Z) :
    (audible D x s X).clip T m =
      (T.stock x m).coupon D (T.songs x m s X slots) := by
  refine congrArg (D.weave.weave _) (funext fun a => ?_)
  exact dite_eq_left (slots _ a.1.2)

lemma Splits.panelCut (sp : T.Splits A P Q) (u : T.Uniform k m)
    (slots : ∀ b ∈ A, b.slot ∈ Z) :
    D.weave.act (sp.gate R S.chassis x u) (D.weave.mul
      ((T.stock x m).coupon D (T.songs x m s X (fun _ hb => slots _ (sp.sub hb))))
      (D.panelCut x k.layer Q s X (A.withZoom k.zoom))) =
      D.panelCut x k.layer P s X (A.withZoom k.zoom) := by
  rw [← audible_clip, ← audible_report _ _ _ _ _ slots, ← audible_report _ _ _ _ _ slots]
  exact sp.act u (audible D x s X)

namespace Splits
variable {I : Type*} (r : Station I l y) (i : I)

abbrev tracks (sp : T.Splits A P Q) (r : Station I l y) (i : I) (m : Micro)
    (X : r.poses A i) :=
  T.songs r.x m (r.s i) X (fun _ hb => Finset.mem_image_of_mem _ (sp.sub hb))

lemma cut (sp : T.Splits A P Q) (u : T.Uniform (r.lens i) m) (X : r.poses A i) :
    D.weave.act (sp.gate R S.chassis r.x u) (D.weave.mul
      ((T.stock r.x m).coupon D (sp.tracks r i m X))
      (r.cut D Q A i X)) = r.cut D P A i X :=
  sp.panelCut D _ _ X u (fun _ hb => Finset.mem_image_of_mem _ hb)

lemma cut_flip (sp : T.Splits A P Q) (u : T.Uniform (r.lens i) m) (X : r.poses A i) :
    D.weave.act (sp.flip R S.chassis r.x u) (D.weave.mul
      (r.cut D Q A i X)
      ((T.stock r.x m).coupon D (sp.tracks r i m X))) = r.cut D P A i X := by
  rw [flip, Weaver.act_trans, Weaver.act_swap]
  exact sp.cut D r i u X

end Splits
end Take

end OAI.NumberTheory.Langlands.LatticeModifications
