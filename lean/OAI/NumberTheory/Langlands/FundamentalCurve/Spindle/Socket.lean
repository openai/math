module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ClearStrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Bench
public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol

/-!
# Clarity on rooms and products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

/-- Strict wire frame for an object. -/
structure Socket (X : Raw U R) where
  base : Clear U R
  strict : X = amber U R base

namespace Socket

variable {X Y Z W : Raw U R} (p : Socket X) (q : Socket Y)

@[instance_reducible] def pin (T : Clear U R) : Socket (amber U R T) := ⟨T,rfl⟩

@[instance_reducible] def plus : Socket (bip X Y) :=
  ⟨bip p.base q.base, congrArg₂ bip p.strict q.strict⟩

@[instance_reducible] def tensor : Socket (X ⊗ₒ Y) :=
  ⟨p.base ⊗ₒ q.base, congrArg₂ (fun a b => a ⊗ₒ b) p.strict q.strict⟩

def iso : IsoA X (amber U R p.base) := .ofEq p.strict

def Clean (f : Mor X Y) : Prop :=
  ∃ g : Mor p.base q.base, (amber U R).map g =
    (cast (congrArg₂ Mor p.strict q.strict) f)

def White (K : Sb X) : Prop :=
  ClearCut (X := p.base) (cast (congrArg Sb p.strict) K)

lemma is_strict : p.iso.IsRefl := ⟨_,rfl⟩

lemma white_iff (e : IsoA X (amber U R p.base)) (he : e.IsRefl) (K) :
    p.White K ↔ ClearCut (e.hom.push K) := by
  have := he.unique p.is_strict
  subst e
  obtain ⟨_,rfl⟩ := p
  rw [iso,IsoA.ofEq_rfl,IsoA.refl_hom,Mor.aid_push]
  exact Iff.rfl

@[elab_as_elim] lemma cases_pin {P : ∀ X : Raw U R, Socket X → Prop}
    (p : Socket X) (pin : ∀ A, P _ (pin A)) : P X p := by
  obtain ⟨_,rfl⟩ := p
  exact pin _

lemma pin_clean {A B : Clear U R} {f} :
    (pin A).Clean (pin B) f ↔ ∃ g : Mor A B, (amber U R).map g = f := Iff.rfl

lemma aid : p.Clean p (Langlands.aid _) := by
  induction p using cases_pin
  exact pin_clean.mpr ⟨_,(amber U R).map_aid _⟩

lemma zero : p.Clean q 0 := by
  induction p using cases_pin
  induction q using cases_pin
  exact pin_clean.mpr ⟨_,(amber U R).map_zero ..⟩

variable {p q} {r : Socket Z} {s : Socket W}

lemma Clean.seq {f g} (h : p.Clean q f) (k : q.Clean r g) : p.Clean r (f ≫ₐ g) := by
  induction p using cases_pin
  induction q using cases_pin
  induction r using cases_pin
  rw [pin_clean] at *
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  exact ⟨_,(amber U R).map_seq ..⟩

lemma Clean.push {f} (h : p.Clean q f) {K} (k : p.White K) : q.White (f.push K) := by
  induction p using cases_pin
  induction q using cases_pin
  obtain ⟨_,rfl⟩ := pin_clean.mp h
  obtain ⟨_,rfl⟩ := (show ClearCut K from k)
  exact ⟨_, (amber_exact U R).sub_push ..⟩

lemma Clean.pull {f} (h : p.Clean q f) {K} (k : q.White K) : p.White (f.pull K) := by
  induction p using cases_pin
  induction q using cases_pin
  obtain ⟨_,rfl⟩ := pin_clean.mp h
  obtain ⟨_,rfl⟩ := (show ClearCut K from k)
  exact ⟨_, (amber_exact U R).sub_pull ..⟩

lemma White.sup {K L} (h : p.White K) (k : p.White L) : p.White (K ⊔ L) := by
  induction p using cases_pin
  obtain ⟨_,rfl⟩ := (show ClearCut K from h)
  obtain ⟨_,rfl⟩ := (show ClearCut L from k)
  exact ⟨_, (amber_exact U R).sub_sup ..⟩

lemma White.inf {K L} (h : p.White K) (k : p.White L) : p.White (K ⊓ L) := by
  induction p using cases_pin
  obtain ⟨_,rfl⟩ := (show ClearCut K from h)
  obtain ⟨_,rfl⟩ := (show ClearCut L from k)
  exact ⟨_, (amber_exact U R).sub_inf ..⟩

lemma bot (p : Socket X) : p.White ⊥ := by
  induction p using cases_pin
  exact ⟨_, (amber U R).sub_bot ..⟩

lemma top (p : Socket X) : p.White ⊤ := by
  induction p using cases_pin
  exact ⟨_, (amber U R).sub_top ..⟩

lemma fin_sup {ι : Type*} {f} (h : ∀ i : ι, p.White (f i)) (s : Finset ι) :
    p.White (s.sup f) :=
  Finset.sup_induction p.bot (fun _ h _ k => h.sup k) (fun i _ => h i)

lemma Clean.bip {f g} (h : p.Clean q f) (k : r.Clean s g) :
    (p.plus r).Clean (q.plus s) (bip.map f g) := by
  induction p using cases_pin
  induction q using cases_pin
  induction r using cases_pin
  induction s using cases_pin
  obtain ⟨f,rfl⟩ := pin_clean.mp h
  obtain ⟨g,rfl⟩ := pin_clean.mp k
  refine pin_clean.mpr ⟨bip.map f g,?_⟩
  simpa only [amber_bip,IsoA.refl_hom,Mor.seq_aid,Mor.aid_seq] using
    (amber U R).bipIso_natural f g

lemma bip_out {f} (h : p.Clean r (bip.inl ≫ₐ f)) (k : q.Clean r (bip.inr ≫ₐ f)) :
    (p.plus q).Clean r f := by
  induction p using cases_pin
  induction q using cases_pin
  induction r using cases_pin
  obtain ⟨g,e⟩ := pin_clean.mp h
  obtain ⟨u,i⟩ := pin_clean.mp k
  refine pin_clean.mpr ⟨bip.desc g u,?_⟩
  have t := (amber U R).bipIso_desc g u
  erw [amber_bip,IsoA.refl_inv,Mor.aid_seq,e,i] at t
  rw [t]
  exact bip.ext_out (by simp) (by simp)

lemma Clean.tensor {f g} (h : p.Clean q f) (k : r.Clean s g) :
    (p.tensor r).Clean (q.tensor s) (f ⊗ₐ g) := by
  induction p using cases_pin
  induction q using cases_pin
  induction r using cases_pin
  induction s using cases_pin
  obtain ⟨f,rfl⟩ := pin_clean.mp h
  obtain ⟨g,rfl⟩ := pin_clean.mp k
  refine pin_clean.mpr ⟨f ⊗ₐ g,?_⟩
  have t := (amber U R).mul_nat f g
  erw [amber_mul,amber_mul,IsoA.refl_hom,IsoA.refl_hom,Mor.aid_seq,Mor.seq_aid] at t
  exact t.symm

variable (p q r s)

lemma braid : (p.tensor q).Clean (q.tensor p) (tBraid X Y).hom := by
  induction p using cases_pin
  induction q using cases_pin
  rename_i A B
  refine pin_clean.mpr ⟨(tBraid A B).hom,?_⟩
  have t := (amber U R).braid A B
  erw [amber_mul,amber_mul,IsoA.refl_hom,IsoA.refl_hom,Mor.aid_seq,Mor.seq_aid] at t
  exact t

lemma assoc_map (A B C : Clear U R) :
    (amber U R).iso (tAssoc A B C) =
    tAssoc (amber U R A) (amber U R B) (amber U R C) := by
  apply IsoA.ext
  have t := (amber U R).assoc A B C
  erw [amber_mul,amber_mul,amber_mul,amber_mul] at t
  simp only [IsoA.refl_hom,tMap_aid] at t
  erw [Mor.aid_seq,Mor.aid_seq,Mor.aid_seq,Mor.seq_aid] at t
  exact t

lemma assoc :
    ((p.tensor q).tensor r).Clean (p.tensor (q.tensor r)) (tAssoc X Y Z).hom := by
  induction p using cases_pin
  induction q using cases_pin
  induction r using cases_pin
  rename_i A B C
  exact pin_clean.mpr ⟨(tAssoc A B C).hom, congrArg IsoA.hom (assoc_map A B C)⟩

lemma assoc_inv :
    (p.tensor (q.tensor r)).Clean ((p.tensor q).tensor r) (tAssoc X Y Z).inv := by
  induction p using cases_pin
  induction q using cases_pin
  induction r using cases_pin
  rename_i A B C
  exact pin_clean.mpr ⟨(tAssoc A B C).inv, congrArg IsoA.inv (assoc_map A B C)⟩

lemma swap :
    ((p.tensor q).tensor (r.tensor s)).Clean ((p.tensor r).tensor (q.tensor s))
      (tInterchange X Y Z W).hom :=
  (assoc ..).seq ((p.aid.tensor
    ((assoc_inv ..).seq (((q.braid r).tensor s.aid).seq (assoc ..)))).seq (assoc_inv ..))

variable {N : Ac.{0}} [Tensor N] (b : Rack N U R)

lemma strict_lift (w : Ctx Noise) : (b.liftIso w).IsRefl := by
  obtain ⟨s,label⟩ := w
  induction s with
  | one => exact IsoA.isRefl_refl _
  | leaf => exact IsoA.isRefl_refl _
  | pair s t h k => exact strict_tensor (h (label ∘ Sum.inl)) (k (label ∘ Sum.inr))

lemma strict_room (w : Ctx Noise) (E : N) : (b.roomIso w E).IsRefl :=
  strict_tensor (strict_lift ..) (IsoA.isRefl_refl _)

@[instance_reducible] def mount (w : Ctx Noise) : Socket (w.eval b.rawSlot) :=
  ⟨w.eval b.slot, (strict_lift b w).choose.symm⟩

@[instance_reducible] def room (w : Ctx Noise) (E : N) : Socket (b.rawRoom w E) :=
  (mount b w).tensor (pin (b.amp E))

lemma white_room (w : Ctx Noise) (E : N) (K) :
    (room b w E).White K ↔ b.IsClear K :=
  white_iff (room b w E) (b.roomIso w E).symm (strict_symm (strict_room b w E)) K

variable {b} {M : ModeAlg} (r : Rig M b)

lemma join (w v : Ctx Noise) (E F : N) :
    ((room b w E).tensor (room b v F)).Clean (room b (w.pair v) (E ⊗ₒ F))
      (r.stage.join w v E F).hom := by
  refine (swap (mount b w) (pin (b.amp E)) (mount b v) (pin (b.amp F))).seq
    (((mount b w).tensor (mount b v)).aid.tensor
      (g := (r.stage.amp.mul E F).hom)
      (s := pin (b.amp (E ⊗ₒ F))) ?_)
  refine pin_clean.mpr ⟨(b.amp.mul E F).hom,?_⟩
  change _ = ((amber U R).mul (b.amp E) (b.amp F)).hom ≫ₐ
    (amber U R).map (b.amp.mul E F).hom
  erw [amber_mul,IsoA.refl_hom,Mor.aid_seq]

lemma table (w : Ctx Noise) {E F : N} (f : Mor E F) :
    (room b w E).Clean (room b w F) ((r.stage.table w).map f) :=
  (mount b w).aid.tensor (pin_clean.mpr ⟨b.amp.map f,rfl⟩)

lemma couple (w : Ctx Noise) (E F : N) :
    ((room b w E).plus (room b w F)).Clean (room b w (bip E F))
      ((r.stage.table w).bipIso E F).inv :=
  bip_out (by erw [AF.bipIso_inl_inv (r.stage.table w) E F]; exact table ..)
    (by erw [AF.bipIso_inr_inv (r.stage.table w) E F]; exact table ..)

end Socket

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
