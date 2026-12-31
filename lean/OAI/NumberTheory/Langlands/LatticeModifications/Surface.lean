module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
public import Mathlib.Topology.Basic

/-!
# An API for envelopes

A `Surface` is order data: how high an offer a given lattice target can bear at
a given site. This avoids taking infinite joins before knowing a bound on length.
A lattice *forms* the envelope if, also through any constant lowering, it is the
least such target. Supply of envelopes (`Rich`, typically over a restricted
domain) will be proved for the actual surfaces made with arrays.

Keep domains as sets (e.g. boxes, clopens in the sky of samples, or unions such
as the entire anchored range). The height is a function of sites, considered
only on the given domain. Algebra is pointwise; `Forms` does not require a
continuity hypothesis itself.

* Take care using `env`: without existence, it has no significance.
* Until one has existence, `Covers` is the right notion. It still allows one
  to say things like "fails at x" (e.g. as input to the sampler).
* The same API applies if e.g. only probing on a fixed finite total width, via
  requests lower than that width (then `Rich` might not hold).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Order data of lattice offers. `bears a x c` if target `a` bears height `c`
at site `x`. -/
structure Surface (X A : Type*) [Preorder A] where
  bears : A → X → ℝ → Prop
  up' : ∀ {a b : A} {x : X} {c : ℝ}, bears a x c → a ≤ b → bears b x c
  down' : ∀ {a : A} {x : X} {c d : ℝ}, bears a x c → d ≤ c → bears a x d
  zero' : ∀ (a : A) (x : X), bears a x 0
  close' : ∀ {a : A} {x : X} {c : ℝ}, (∀ d < c, bears a x d) → bears a x c

namespace Surface

variable {X A : Type*}

section Preorder
variable [Preorder A]

/-- `a` covers the prescription on `D` with height `h`. -/
def Covers (P : Surface X A) (a : A) (D : Set X) (h : X → ℝ) : Prop :=
  ∀ x ∈ D, P.bears a x (h x)

variable {P : Surface X A} {a b : A} {D E : Set X} {x : X} {c d : ℝ} {h g : X → ℝ}

lemma bears.up (e : P.bears a x c) (ab : a ≤ b) : P.bears b x c := P.up' e ab

lemma bears.down (e : P.bears a x c) (dc : d ≤ c) : P.bears a x d := P.down' e dc

lemma bears_free (P : Surface X A) (d0 : d ≤ 0) : P.bears a x d := (P.zero' a x).down d0

lemma Covers.up (e : P.Covers a D h) (ab : a ≤ b) : P.Covers b D h :=
  fun x hx => (e x hx).up ab

lemma Covers.down (e : P.Covers a D h) (gh : ∀ x ∈ D, g x ≤ h x) : P.Covers a D g :=
  fun x hx => (e x hx).down (gh x hx)

lemma Covers.subdomain (e : P.Covers a D h) (s : E ⊆ D) : P.Covers a E h :=
  fun x hx => e x (s hx)

lemma covers_free (P : Surface X A) (h0 : ∀ x ∈ D, h x ≤ 0) :
    P.Covers a D h :=
  fun x hx => P.bears_free (h0 x hx)

@[simp]
lemma covers_union : P.Covers a (D ∪ E) h ↔ P.Covers a D h ∧ P.Covers a E h :=
  ⟨fun t => ⟨fun x h => t x (Or.inl h), fun x h => t x (Or.inr h)⟩,
   fun ⟨l,r⟩ x h => Or.elim h (l x) (r x)⟩

@[simp]
lemma covers_iUnion {ι : Sort*} {d : ι → Set X} :
    P.Covers a (⋃ i, d i) h ↔ ∀ i, P.Covers a (d i) h :=
  ⟨fun t i x h => t x (Set.mem_iUnion.mpr ⟨i,h⟩),
   fun u x h => (Set.mem_iUnion.mp h).elim fun i hi => u i x hi⟩

lemma bears_max : P.bears a x (max c d) ↔ P.bears a x c ∧ P.bears a x d :=
  ⟨fun h => ⟨h.down (le_max_left ..), h.down (le_max_right ..)⟩,
   fun ⟨l,r⟩ => (max_choice c d).elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ r)⟩

@[simp]
lemma covers_max :
    P.Covers a D (fun x => max (h x) (g x)) ↔ P.Covers a D h ∧ P.Covers a D g := by
  simp only [Covers, bears_max, forall_and]

end Preorder

variable [Lattice A] [Ranked A] [Lowers A]

/-- `a` is the least covering target; likewise after lowering by a constant. -/
def Forms (P : Surface X A) (a : A) (D : Set X) (h : X → ℝ) : Prop :=
  ∀ s, 0 ≤ s → ∀ b, lower s a ≤ b ↔ P.Covers b D (fun x => h x - s)

variable {P : Surface X A} {a b : A} {D E : Set X} {h g : X → ℝ}

namespace Forms

lemma le_iff (e : P.Forms a D h) : a ≤ b ↔ P.Covers b D h := by
  simpa only [lower_zero, sub_zero] using e 0 le_rfl b

lemma covers (e : P.Forms a D h) : P.Covers a D h := e.le_iff.mp le_rfl

lemma le (e : P.Forms a D h) (f : P.Covers b D h) : a ≤ b := e.le_iff.mpr f

lemma mono (e : P.Forms a D h) (f : P.Forms b D g)
    (hg : ∀ x ∈ D, h x ≤ g x) : a ≤ b :=
  e.le (f.covers.down hg)

lemma extend (e : P.Forms a D h) (f : P.Forms b E h) (de : D ⊆ E) : a ≤ b :=
  e.le (f.covers.subdomain de)

lemma eq (e : P.Forms a D h) (f : P.Forms b D h) : a = b :=
  le_antisymm (e.le f.covers) (f.le e.covers)

lemma congr (e : P.Forms a D h) (hg : Set.EqOn h g D) : P.Forms a D g := by
  intro s hs b
  rw [e s hs b]
  constructor <;> intro t <;> apply t.down <;> intro x hx <;> simp only [hg hx,le_refl]

lemma union (e : P.Forms a D h) (f : P.Forms b E h) :
    P.Forms (a ⊔ b) (D ∪ E) h := by
  intro s hs z
  rw [lower_sup, sup_le_iff, e s hs, f s hs, covers_union]

lemma max (e : P.Forms a D h) (f : P.Forms b D g) :
    P.Forms (a ⊔ b) D (fun x => max (h x) (g x)) := by
  intro s hs z
  rw [lower_sup, sup_le_iff, e s hs, f s hs, ← covers_max]
  simp only [max_sub_sub_right]

lemma lower (e : P.Forms a D h) {s : ℝ} (hs : 0 ≤ s) :
    P.Forms (lower s a) D (fun x => h x - s) := by
  intro t ht z
  rw [← lower_add ht hs,add_comm t, e _ (add_nonneg hs ht)]
  simp only [sub_add_eq_sub_sub]
end Forms
variable [OrderBot A]

lemma forms_free (P : Surface X A) (h0 : ∀ x ∈ D, h x ≤ 0) : P.Forms ⊥ D h := by
  intro s hs z
  rw [lower_bot]
  exact iff_of_true bot_le (P.covers_free fun x hx => sub_nonpos.mpr ((h0 x hx).trans hs))

open Classical in
/-- The envelope, when formed (otherwise the arbitrary value ⊥). -/
noncomputable def env (P : Surface X A) (D : Set X) (h : X → ℝ) : A :=
  if ex : ∃ a, P.Forms a D h then ex.choose else ⊥

lemma forms_env (ex : ∃ a, P.Forms a D h) : P.Forms (P.env D h) D h := by
  rw [env,dite_eq_left ex]
  exact ex.choose_spec

lemma Forms.env (e : P.Forms a D h) : P.env D h = a := (forms_env ⟨_,e⟩).eq e

lemma env_free (P : Surface X A) (h0 : ∀ x ∈ D, h x ≤ 0) : P.env D h = ⊥ :=
  (P.forms_free h0).env

end Surface

variable {X : Type*} [TopologicalSpace X]

/-- A bounded-above offer, lower semicontinuous at positive heights.
For a positive constant offer, this implies the domain is open. -/
structure Soft (D : Set X) (h : X → ℝ) : Prop where
  above : ∃ H, ∀ x ∈ D, h x ≤ H
  isOpen (c : ℝ) : 0 ≤ c → IsOpen {x ∈ D | c < h x}

namespace Soft
variable {D E : Set X} {h g : X → ℝ}

lemma const (o : IsOpen D) (b : ℝ) : Soft D (fun _ => b) := by
  refine ⟨⟨_, fun _ _ => le_refl b⟩, fun c _ => ?_⟩
  by_cases e : c < b <;> simp [e, o]

lemma sub_const (f : Soft D h) {s : ℝ} (hs : 0 ≤ s) : Soft D (fun x => h x - s) := by
  obtain ⟨⟨b,hb⟩,o⟩ := f
  refine ⟨⟨b, fun x hx => (sub_le_self _ hs).trans (hb x hx)⟩, fun c hc => ?_⟩
  simpa only [lt_sub_iff_add_lt] using o _ (add_nonneg hc hs)

lemma max (f : Soft D h) (f' : Soft D g) : Soft D (fun x => max (h x) (g x)) := by
  obtain ⟨⟨b,hb⟩,o⟩ := f
  obtain ⟨⟨b',hb'⟩,o'⟩ := f'
  refine ⟨⟨_, fun x hx => max_le_max (hb x hx) (hb' x hx)⟩, fun c hc => ?_⟩
  convert (o c hc).union (o' c hc) using 1
  ext
  simp only [Set.mem_ofPred_eq, lt_max_iff,and_or_left, Set.mem_union]

lemma restrict (f : Soft D h) (e : IsOpen E) (i : E ⊆ D) : Soft E h := by
  obtain ⟨⟨b,hb⟩,o⟩ := f
  refine ⟨⟨b, fun x hx => hb x (i hx)⟩, fun c hc => ?_⟩
  convert e.inter (o c hc) using 1
  ext
  exact ⟨fun ⟨x,y⟩ => ⟨x,i x,y⟩, fun ⟨x,_,y⟩ => ⟨x,y⟩⟩

end Soft

namespace Surface

variable {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

/-- Envelopes available for all soft offers on subsets of `D`. -/
def Rich (P : Surface X A) (D : Set X) : Prop :=
  ∀ ⦃E⦄, E ⊆ D → ∀ ⦃h⦄, Soft E h → P.Forms (P.env E h) E h

variable {P : Surface X A} {D E : Set X} {h : X → ℝ}

lemma Rich.forms (r : P.Rich D) (f : Soft D h) : P.Forms (P.env D h) D h :=
  r (Set.Subset.refl _) f

lemma Rich.subset (r : P.Rich D) (s : E ⊆ D) : P.Rich E :=
  fun _ t => r (t.trans s)

end Surface
end OAI.NumberTheory.Langlands.LatticeModifications
