module

public import OAI.NumberTheory.Langlands.SplitBook.Precomp

/-!
# Split rays

Data-only version of `SplitBook`. Also its homogeneous, ray version:
signed directions now have a nonnegative time parameter. At every time
one gets a SplitBook in a pointed metric space, and for each direction
one has an affinely parametrized geodesic ray.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

/-- Positive or negative pole. -/
inductive Polarity
  | pos
  | neg
deriving DecidableEq

/-- Data for a split book. -/
structure SplitData (R X : Type*) where
  pt : Polarity → R → X
  rk : R → ℝ

/-- Rays. -/
structure SplitRay (R X : Type*) where
  pt : Polarity → R → ℝ → X
  weight : R → ℝ

variable {R X Y : Type*}

def SplitRay.slice (P : SplitRay R X) (t : ℝ) : SplitData R X where
  pt a f := P.pt a f t
  rk f := t ^ 2 * P.weight f

/-- View rays in another pointed space. -/
def SplitRay.map (P : SplitRay R X) (f : X → Y) : SplitRay R Y where
  pt a x t := f (P.pt a x t)
  weight := P.weight

variable [NonUnitalRing R] [Dist X] [Zero X]

namespace SplitBook

def pt (b : SplitBook R X) : Polarity → R → X
  | .pos => b.pos
  | .neg => b.neg

def data (b : SplitBook R X) : SplitData R X := ⟨b.pt, b.rk⟩

lemma pt_norm (b : SplitBook R X) (a) {f} (hf : VReg f) :
    dist (b.pt a f) 0 ^ 2 = b.rk f := by
  cases a
  · exact b.pos_norm hf
  · exact b.neg_norm hf

end SplitBook

/-- The data form a split book. -/
structure SplitData.Valid (d : SplitData R X) : Prop where
  norm (a) {f} : VReg f → dist (d.pt a f) 0 ^ 2 = d.rk f
  rk_add : ∀ {p q}, IsIdempotentElem p → IsIdempotentElem q →
    p * q = 0 → q * p = 0 → d.rk (p + q) = d.rk p + d.rk q
  dual_pair : ∀ {f g}, f * g * f = f → g * f * g = g →
    d.rk f + d.rk g + 2 * pairing (d.pt .pos f) (d.pt .neg g) = 0
  disj_pair : ∀ {f g}, VReg f → VReg g → g * f = 0 → 0 ≤ pairing (d.pt .pos f) (d.pt .neg g)
  pos_le_pair : ∀ {f g h}, VReg f → VReg g → VReg h →
    (∃ a, f * a = h) → (∃ b, g * b = h) → d.rk h ≤ pairing (d.pt .pos f) (d.pt .pos g)
  neg_le_pair : ∀ {f g h}, VReg f → VReg g → VReg h →
    (∃ a, a * f = h) → (∃ b, b * g = h) → d.rk h ≤ pairing (d.pt .neg f) (d.pt .neg g)

/-- The data form split rays. The slice at move zero and
the speed impose all norms of rays. -/
structure SplitRay.Valid (P : SplitRay R X) : Prop where
  slice {t : ℝ} : 0 ≤ t → (P.slice t).Valid
  speed (a) {f} (hf : VReg f) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (P.pt a f t) (P.pt a f u) ^ 2 = (t - u) ^ 2 * P.weight f

lemma SplitBook.data_valid (b : SplitBook R X) : b.data.Valid where
  norm := b.pt_norm
  rk_add := b.rk_add
  dual_pair := b.dual_pair
  disj_pair := b.disj_pair
  pos_le_pair := b.pos_le_pair
  neg_le_pair := b.neg_le_pair

namespace SplitData.Valid

variable {d : SplitData R X} (h : d.Valid)

/-- Certified data as a book. -/
def book : SplitBook R X where
  pos := d.pt .pos
  neg := d.pt .neg
  rk := d.rk
  pos_norm := h.norm .pos
  neg_norm := h.norm .neg
  rk_add := h.rk_add
  dual_pair := h.dual_pair
  disj_pair := h.disj_pair
  pos_le_pair := h.pos_le_pair
  neg_le_pair := h.neg_le_pair

lemma pt_book (a f) : h.book.pt a f = d.pt a f := by cases a <;> rfl

lemma rk_book (f) : h.book.rk f = d.rk f := rfl

end SplitData.Valid

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands

variable {R T X Y : Type*}

namespace SplitData

def map (d : SplitData R X) (f : X → Y) : SplitData R Y where
  pt a x := f (d.pt a x)
  rk := d.rk

variable [NonUnitalRing R] [Dist X] [Zero X] [Dist Y] [Zero Y]

lemma Valid.map {d : SplitData R X} (hd : d.Valid) (f : X → Y)
    (hz : ∀ a, ∀ {x}, VReg x → dist (f (d.pt a x)) 0 = dist (d.pt a x) 0)
    (hh : ∀ a b, ∀ {x y}, VReg x → VReg y →
      dist (f (d.pt a x)) (f (d.pt b y)) = dist (d.pt a x) (d.pt b y)) : (d.map f).Valid := by
  have k (a b) {x y} (hx : VReg x) (hy : VReg y) :
      pairing ((d.map f).pt a x) ((d.map f).pt b y) =
      pairing (d.pt a x) (d.pt b y) := by
    simp only [pairing, SplitData.map]
    rw [hz _ hx, hz _ hy, hh _ _ hx hy]
  exact {
    norm a {x} hx := (congrArg (· ^ 2) (hz a hx)).trans (hd.norm a hx)
    rk_add := hd.rk_add
    dual_pair h h' := by rw [k _ _ ⟨_, h⟩ ⟨_, h'⟩]; exact hd.dual_pair h h'
    disj_pair hx hy h := by rw [k _ _ hx hy]; exact hd.disj_pair hx hy h
    pos_le_pair hx hy hv h h' := by rw [k _ _ hx hy]; exact hd.pos_le_pair hx hy hv h h'
    neg_le_pair hx hy hv h h' := by rw [k _ _ hx hy]; exact hd.neg_le_pair hx hy hv h h'
  }

end SplitData

def SplitData.pre (d : SplitData R X) (f : T → R) : SplitData T X where
  pt a x := d.pt a (f x)
  rk x := d.rk (f x)

def SplitRay.pre (P : SplitRay R X) (f : T → R) : SplitRay T X where
  pt a x := P.pt a (f x)
  weight x := P.weight (f x)

variable [NonUnitalRing R] [NonUnitalRing T] [Dist X] [Zero X] [Dist Y] [Zero Y]
variable {F : Type*} [FunLike F T R] [NonUnitalRingHomClass F T R]

lemma SplitData.Valid.pre {d : SplitData R X} (h : d.Valid) (f : F) : (d.pre f).Valid := by
  have : (h.book.precomp f).data = d.pre f := by
    unfold SplitBook.data SplitData.pre
    congr 1
    funext a x
    cases a <;> rfl
  rw [← this]
  exact SplitBook.data_valid _

lemma SplitRay.Valid.pre {P : SplitRay R X} (h : P.Valid) (f : F) :
    (P.pre f).Valid where
  slice ht := (h.slice ht).pre f
  speed a {_} hx := h.speed a (hx.map f)

lemma SplitRay.Valid.map {P : SplitRay R X} (h : P.Valid) (f : X → Y)
    (hz : ∀ a, ∀ {x t}, VReg x → 0 ≤ t → dist (f (P.pt a x t)) 0 = dist (P.pt a x t) 0)
    (hh : ∀ a b, ∀ {x y t u}, VReg x → VReg y → 0 ≤ t → 0 ≤ u →
      dist (f (P.pt a x t)) (f (P.pt b y u)) = dist (P.pt a x t) (P.pt b y u)) :
    (P.map f).Valid where
  slice ht := (h.slice ht).map f
    (fun a _ hx => hz a hx ht) (fun a b _ _ hx hy => hh a b hx hy ht ht)
  speed a {_} hx _ _ ht hu := by
    simp only [SplitRay.map]
    rw [hh a a hx hx ht hu]
    exact h.speed a hx ht hu

end OAI.NumberTheory.Langlands
