module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Torsor
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Encoding torsors

A model with strict pullback and addition, using 1-cocycles on the
category of points with values in local rings.

A `Code` on X with coefficients in G specifies for each local-ring
point x a fiber identified (at the level of sets) with G, with
twisted transition under maps of points. Namely a map of points sends
g to (g pushed forward) plus (a cocycle value on this map of points).

A section is then described by a `Cochain` whose coboundary is the
cocycle. Not every cocycle automatically represents a torsor; we will
impose local triviality for that.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}}

structure Cochain (G : AGp S) (X : SFT S) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} : X.pt s → G.pt s

structure Code (G : AGp S) (X : SFT S) where
  val {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} {s' : S.pt R'}
    (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) : G.pt s'
  cocycle {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    [IsLocalRing R] [IsLocalRing R'] [IsLocalRing R'']
    {s : S.pt R} {s' : S.pt R'} {s'' : S.pt R''}
    (φ : R →+* R') (h : s.map φ = s') (ψ : R' →+* R'') (k : s'.map ψ = s'') (x : X.pt s) :
    val (ψ.comp φ) (by rw [← s.map_map, h, k]) x =
      val ψ k (transferPt X φ h x) + G.map ψ k (val φ h x)

variable {G H K : AGp S} {X Y Z : SFT S}
variable {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
    {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s')

namespace Cochain

@[ext (iff := false)] lemma ext {c d : G.Cochain X}
    (he : ∀ {R : Type} [CommRing R] [IsLocalRing R]
      {s : S.pt R} (x : X.pt s),
      c.val x = d.val x) : c = d := by
  cases c; cases d; congr; funext; apply he

instance : Zero (G.Cochain X) := ⟨⟨fun _ => 0⟩⟩

instance : Add (G.Cochain X) :=
  ⟨fun c d => ⟨fun x => c.val x + d.val x⟩⟩

instance : Neg (G.Cochain X) :=
  ⟨fun c => ⟨fun x => -c.val x⟩⟩

@[simp] lemma zero_val (x : X.pt s) : (0 : G.Cochain X).val x = 0 := rfl
@[simp] lemma add_val (c d : G.Cochain X) (x : X.pt s) :
    (c + d).val x = c.val x + d.val x := rfl
@[simp] lemma neg_val (c : G.Cochain X) (x : X.pt s) :
    (-c).val x = -c.val x := rfl

instance : AddCommGroup (G.Cochain X) where
  add_assoc _ _ _ := by ext1; simp [add_assoc]
  zero_add _ := by ext1; simp
  add_zero _ := by ext1; simp
  neg_add_cancel _ := by ext1; simp
  add_comm _ _ := by ext1; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

def ev (x : X.pt s) : G.Cochain X →+ G.pt s where
  toFun c := c.val x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma ev_apply (x : X.pt s) (c : G.Cochain X) : ev x c = c.val x := rfl

@[simp] lemma sub_val (c d : G.Cochain X) (x : X.pt s) :
    (c - d).val x = c.val x - d.val x := map_sub (ev x) c d

@[simp] lemma nsmul_val (c : G.Cochain X) (n : ℕ) (x : X.pt s) :
    (n • c).val x = n • c.val x := map_nsmul (ev x) n c

@[simp] lemma zsmul_val (c : G.Cochain X) (n : ℤ) (x : X.pt s) :
    (n • c).val x = n • c.val x := map_zsmul (ev x) n c

/-- Pull back along a morphism. -/
def pull (f : Y ⟶ X) : G.Cochain X →+ G.Cochain Y where
  toFun c := ⟨fun x => c.val (f.pt x)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma pull_val (f : Y ⟶ X) (c : G.Cochain X) (x : Y.pt s) :
    (pull f c).val x = c.val (f.pt x) := rfl

@[simp] lemma pull_id (c : G.Cochain X) : pull (𝟙 X) c = c := by ext1; simp

lemma pull_comp (f : Y ⟶ X) (g : Z ⟶ Y) (c : G.Cochain X) :
    pull g (pull f c) = pull (g ≫ f) c := by ext1; simp

/-- Push coefficients along a homomorphism. -/
def push (p : G ⟶ H) : G.Cochain X →+ H.Cochain X where
  toFun c := ⟨fun x => p.pt _ (c.val x)⟩
  map_zero' := ext (fun _ => map_zero _)
  map_add' _ _ := ext (fun _ => map_add _ _ _)

@[simp] lemma push_val (p : G ⟶ H) (c : G.Cochain X) (x : X.pt s) :
    (c.push p).val x = p.pt _ (c.val x) := rfl

@[simp] lemma push_id (c : G.Cochain X) : c.push (𝟙 G) = c := rfl

lemma push_comp (p : G ⟶ H) (q : H ⟶ K) (c : G.Cochain X) :
    (c.push p).push q = c.push (p ≫ q) := rfl

@[simp] lemma push_zero (c : G.Cochain X) : c.push (0 : G ⟶ H) = 0 := rfl

@[simp] lemma push_add (p q : G ⟶ H) (c : G.Cochain X) :
    c.push (p+q) = c.push p + c.push q := rfl

@[simp] lemma pull_push (p : G ⟶ H) (f : Y ⟶ X) (c : G.Cochain X) :
    (c.push p).pull f = (c.pull f).push p := rfl

end Cochain

namespace Code

@[ext (iff := false)] lemma ext {c d : G.Code X}
    (he : ∀ {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') (x : X.pt s),
      c.val φ h x = d.val φ h x) : c = d := by
  cases c; cases d; congr; funext; apply he

instance : Zero (G.Code X) := ⟨⟨fun _ _ _ => 0, by simp⟩⟩

instance : Add (G.Code X) :=
  ⟨fun c d => ⟨fun φ h x => c.val φ h x + d.val φ h x, by
    intro _ _ _ _ _ _ _ _ _ _ _ _ u hu v hv x
    rw [c.cocycle u hu v hv, d.cocycle u hu v hv, map_add]
    abel⟩⟩

instance : Neg (G.Code X) :=
  ⟨fun c => ⟨fun φ h x => -c.val φ h x, by
    intro _ _ _ _ _ _ _ _ _ _ _ _ u hu v hv x
    rw [c.cocycle u hu v hv, map_neg]; abel⟩⟩

@[simp] lemma zero_val (x : X.pt s) : (0 : G.Code X).val φ h x = 0 := rfl
@[simp] lemma add_val (c d : G.Code X) (x : X.pt s) :
    (c + d).val φ h x = c.val φ h x + d.val φ h x := rfl
@[simp] lemma neg_val (c : G.Code X) (x : X.pt s) :
    (-c).val φ h x = -c.val φ h x := rfl

instance : AddCommGroup (G.Code X) where
  add_assoc _ _ _ := by ext1; simp [add_assoc]
  zero_add _ := by ext1; simp
  add_zero _ := by ext1; simp
  neg_add_cancel _ := by ext1; simp
  add_comm _ _ := by ext1; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

def ev (x : X.pt s) : G.Code X →+ G.pt s' where
  toFun c := c.val φ h x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma ev_apply (x : X.pt s) (c : G.Code X) : ev φ h x c = c.val φ h x := rfl

@[simp] lemma sub_val (c d : G.Code X) (x : X.pt s) :
    (c - d).val φ h x = c.val φ h x - d.val φ h x := map_sub (ev φ h x) c d

@[simp] lemma nsmul_val (c : G.Code X) (n : ℕ) (x : X.pt s) :
    (n • c).val φ h x = n • c.val φ h x := map_nsmul (ev φ h x) n c

@[simp] lemma zsmul_val (c : G.Code X) (n : ℤ) (x : X.pt s) :
    (n • c).val φ h x = n • c.val φ h x := map_zsmul (ev φ h x) n c

/-- Pull back along a morphism. -/
def pull (f : Y ⟶ X) : G.Code X →+ G.Code Y where
  toFun c := ⟨fun φ h x => c.val φ h (f.pt x), by
    intro _ _ _ _ _ _ _ _ _ _ _ _ u hu v hv x
    rw [pt_transferPt]
    exact c.cocycle u hu v hv _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma pull_val (f : Y ⟶ X) (c : G.Code X) (x : Y.pt s) :
    (pull f c).val φ h x = c.val φ h (f.pt x) := rfl

@[simp] lemma pull_id (c : G.Code X) : pull (𝟙 X) c = c := by ext1; simp

lemma pull_comp (f : Y ⟶ X) (g : Z ⟶ Y) (c : G.Code X) :
    pull g (pull f c) = pull (g ≫ f) c := by ext1; simp

/-- Push coefficients along a homomorphism. -/
def push (p : G ⟶ H) : G.Code X →+ H.Code X where
  toFun c := ⟨fun φ h x => p.pt _ (c.val φ h x), by
    intro _ _ _ _ _ _ _ _ _ _ _ _ u hu v hv x
    rw [c.cocycle u hu v hv, map_add, p.naturality]⟩
  map_zero' := ext (fun φ h x => map_zero _)
  map_add' _ _ := ext (fun φ h x => map_add _ _ _)

@[simp] lemma push_val (p : G ⟶ H) (c : G.Code X) (x : X.pt s) :
    (c.push p).val φ h x = p.pt _ (c.val φ h x) := rfl

@[simp] lemma push_id (c : G.Code X) : c.push (𝟙 G) = c := rfl

lemma push_comp (p : G ⟶ H) (q : H ⟶ K) (c : G.Code X) :
    (c.push p).push q = c.push (p ≫ q) := rfl

@[simp] lemma push_zero (c : G.Code X) : c.push (0 : G ⟶ H) = 0 := rfl

@[simp] lemma push_add (p q : G ⟶ H) (c : G.Code X) :
    c.push (p+q) = c.push p + c.push q := rfl

@[simp] lemma pull_push (p : G ⟶ H) (f : Y ⟶ X) (c : G.Code X) :
    (c.push p).pull f = (c.pull f).push p := rfl

end Code

namespace Cochain

/-- Coboundary. -/
def d : G.Cochain X →+ G.Code X where
  toFun r := ⟨fun φ h x => r.val (transferPt X φ h x) - G.map φ h (r.val x), by
    intros; rw [map_sub, transferPt_comp, map_map]; abel⟩
  map_zero' := Code.ext (by simp)
  map_add' _ _ := Code.ext (by intros; simp; abel)

lemma d_val (r : G.Cochain X) (x : X.pt s) :
    r.d.val φ h x = r.val (transferPt X φ h x) - G.map φ h (r.val x) := rfl

lemma move (r : G.Cochain X) (x : X.pt s) :
    r.val (transferPt X φ h x) = r.d.val φ h x + G.map φ h (r.val x) := by
  rw [d_val, sub_add_cancel]

lemma d_eq (r : G.Cochain X) (c : G.Code X) :
    r.d = c ↔ ∀ {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') (x : X.pt s),
      r.val (transferPt X φ h x) = c.val φ h x + G.map φ h (r.val x) := by
  constructor
  · rintro rfl; intros; exact move ..
  · intro e; ext1; rw [d_val, e, add_sub_cancel_right]

@[simp] lemma d_pull (r : G.Cochain X) (f : Y ⟶ X) :
    (r.pull f).d = r.d.pull f := by ext1; simp [d_val]

@[simp] lemma d_push (r : G.Cochain X) (p : G ⟶ H) :
    (r.push p).d = r.d.push p := by ext1; simp [d_val]

/-- Section of the zero code. -/
def ofHom (f : X ⟶ G.alg) : G.Cochain X := ⟨fun x => G.run f x⟩

@[simp] lemma ofHom_val (f : X ⟶ G.alg) (x : X.pt s) :
    (ofHom (G := G) f).val x = G.run f x := rfl

@[simp] lemma d_ofHom (f : X ⟶ G.alg) : (ofHom (G := G) f).d = 0 := by
  ext1; simp [d_val, run_transferPt]

@[simp] lemma pull_ofHom (f : X ⟶ G.alg) (g : Y ⟶ X) :
    (ofHom (G := G) f).pull g = ofHom (g ≫ f) := by ext1; simp

@[simp] lemma push_ofHom (f : X ⟶ G.alg) (p : G ⟶ H) :
    (ofHom f).push p = ofHom (f ≫ p.alg) := by ext1; simp [run]

lemma ofHom_injective : Function.Injective (ofHom : (X ⟶ G.alg) → G.Cochain X) :=
  fun _ _ h => G.run_ext_local (fun x => congrArg (fun c : G.Cochain X => c.val x) h)

lemma exists_ofHom [IsLocallyNoetherian S] {r : G.Cochain X} (hr : r.d = 0) :
    ∃ f, ofHom f = r := by
  obtain ⟨f,hf⟩ := SFT.exists_hom_of_localPt
    (fun x => G.rawEquiv _ (r.val x)) (by
      intro R R' _ _ _ _ s x φ
      rw [map_rawEquiv, ← transferPt_rfl, move, hr, Code.zero_val, zero_add])
  exact ⟨f, by ext1; simp [run, hf]⟩

end Cochain

namespace Code

/-- Has a section. -/
def Split (c : G.Code X) : Prop := ∃ r : G.Cochain X, r.d = c

lemma split_d (r : G.Cochain X) : r.d.Split := ⟨_, rfl⟩

namespace Split

variable {c d : G.Code X}

lemma zero : Split (0 : G.Code X) := ⟨0, map_zero _⟩

lemma add (hc : c.Split) (hd : d.Split) : (c+d).Split := by
  obtain ⟨r,rfl⟩ := hc; obtain ⟨s,rfl⟩ := hd; exact ⟨_, map_add _ _ _⟩

lemma neg (h : c.Split) : (-c).Split := by
  obtain ⟨r,rfl⟩ := h; exact ⟨_, map_neg _ _⟩

lemma sub (hc : c.Split) (hd : d.Split) : (c-d).Split := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

lemma nsmul (h : c.Split) (n : ℕ) : (n • c).Split := by
  obtain ⟨r,rfl⟩ := h; exact ⟨_, map_nsmul _ _ _⟩

lemma pull (h : c.Split) (f : Y ⟶ X) : (c.pull f).Split := by
  obtain ⟨r,rfl⟩ := h; exact ⟨_, Cochain.d_pull _ _⟩

lemma push (h : c.Split) (p : G ⟶ H) : (c.push p).Split := by
  obtain ⟨r,rfl⟩ := h; exact ⟨_, Cochain.d_push _ _⟩

end Split

variable [IsLocallyNoetherian S] {c d : G.Code X}

/-- Zariski locally trivial. -/
def ZLT (c : G.Code X) : Prop :=
  ∀ x : X.X, ∃ U : X.X.Opens, x ∈ U ∧ (c.pull (X.openImm U)).Split

lemma Split.zlt (h : c.Split) : c.ZLT := fun _ => ⟨⊤, trivial, h.pull _⟩

lemma Split.open_mono {U V : X.X.Opens} (h : (c.pull (X.openImm U)).Split) (le : V ≤ U) :
    (c.pull (X.openImm V)).Split := by
  simpa [pull_comp] using h.pull (X.openIncl le)

lemma ZLT.zero : ZLT (0 : G.Code X) := Split.zero.zlt

lemma ZLT.pull (h : c.ZLT) (f : Y ⟶ X) : (c.pull f).ZLT := by
  intro y
  obtain ⟨U,hy,t⟩ := h (f.hom y)
  exact ⟨f.hom ⁻¹ᵁ U, hy, by simpa [pull_comp] using t.pull (f.openSub _ U le_rfl)⟩

lemma ZLT.push (h : c.ZLT) (p : G ⟶ H) : (c.push p).ZLT := by
  intro x; obtain ⟨U,hx,t⟩ := h x; exact ⟨U,hx,t.push p⟩

lemma ZLT.add (hc : c.ZLT) (hd : d.ZLT) : (c+d).ZLT := by
  intro x
  obtain ⟨U,hx,t⟩ := hc x; obtain ⟨V,hx',t'⟩ := hd x
  exact ⟨U ⊓ V, ⟨hx,hx'⟩, (t.open_mono inf_le_left).add (t'.open_mono inf_le_right)⟩

lemma ZLT.neg (h : c.ZLT) : (-c).ZLT := by
  intro x; obtain ⟨U,hx,t⟩ := h x; exact ⟨U,hx,t.neg⟩

lemma ZLT.sub (hc : c.ZLT) (hd : d.ZLT) : (c-d).ZLT := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

lemma ZLT.nsmul (h : c.ZLT) (n : ℕ) : (n • c).ZLT := by
  intro x; obtain ⟨U,hx,t⟩ := h x; exact ⟨U,hx,by rw [map_nsmul]; exact t.nsmul n⟩

end Code

end OAI.NumberTheory.Transcendence.AGp
