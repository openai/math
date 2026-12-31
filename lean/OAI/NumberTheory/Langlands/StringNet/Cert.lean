module

public import OAI.NumberTheory.Langlands.StringNet.StringCore
import OAI.NumberTheory.Langlands.StringNet.Unique
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Certifying string computations

Interface for tactics. Boundary data (`Bind`) allows labels to be carried
without changing object expressions. Gate lists tracked difference-style.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.StringNet

open scoped Ac

variable {C : Ac} [Tensor C] {x x' y y' z : C}

structure Bind (x : C) where
  state : State C
  iso : IsoA (val state) x

namespace Bind

@[expose] def leaf (x : C) (n : ℕ) : Bind x :=
  ⟨.leaf ⟨n, x⟩, .refl x⟩

@[expose, instance_reducible] def one : Bind (tUnit C) :=
  ⟨.one, .refl _⟩

@[expose, instance_reducible] def pair (X : Bind x) (Y : Bind y) : Bind (x ⊗ₒ y) :=
  ⟨X.state.pair Y.state, X.iso.tensor Y.iso⟩

@[expose] def via (X : Bind x) (e : IsoA x x') : Bind x' :=
  ⟨X.state, X.iso.trans e⟩

end Bind

@[expose] def tag (X : Bind x) (Y : Bind y) (f : Mor x y) : Mor (val X.state) (val Y.state) :=
  X.iso.hom ≫ₐ f ≫ₐ Y.iso.inv

@[expose] def box (X : Bind x) (Y : Bind y) (f : Mor x y) : Gate C :=
  ⟨X.state, Y.state, tag X Y f⟩

/-- A path using a given list-prefix of gates. -/
def Cert (l m : List (Gate C)) (X : Bind x) (Y : Bind y) (f : Mor x y) : Prop :=
  ∃ r, l = r ++ m ∧ Path r X.state Y.state (tag X Y f)

/-! Freshness certificate by increasing labels. -/

def Segment (i j : ℕ) (X : Bind x) : Prop :=
  i ≤ j ∧ Distinct X.state ∧
    ∀ k, i ≤ (X.state.lab k).tag ∧ (X.state.lab k).tag < j

theorem Segment.one (i : ℕ) : Segment i i (Bind.one (C := C)) :=
  ⟨le_rfl, fun k => k.elim, fun k => k.elim⟩

theorem Segment.leaf (x : C) (i : ℕ) : Segment i (Nat.succ i) (Bind.leaf x i) :=
  ⟨Nat.le_succ _, fun _ _ _ => rfl, fun _ => ⟨le_rfl, Nat.lt_succ_self _⟩⟩

variable {X : Bind x} {Y : Bind y} {Z : Bind z} {i j k : ℕ}

omit [Tensor C] in
private theorem apart_of_tag {U V : State C} (p : ∀ k, (U.lab k).tag < j)
    (q : ∀ k, j ≤ (V.lab k).tag) : Apart U V :=
  fun u v h => (ne_of_lt ((p u).trans_le (q v))) (congrArg Edge.tag h)

theorem Segment.pair (p : Segment i j X) (q : Segment j k Y) :
    Segment i k (X.pair Y) := by
  obtain ⟨p₁, p₂, p₃⟩ := p
  obtain ⟨q₁, q₂, q₃⟩ := q
  have a : Apart X.state Y.state :=
    apart_of_tag (fun u => (p₃ u).2) (fun v => (q₃ v).1)
  refine ⟨p₁.trans q₁, p₂.pair q₂ a, ?_⟩
  rintro (u | v)
  · exact ⟨(p₃ u).1, (p₃ u).2.trans_le q₁⟩
  · exact ⟨p₁.trans (q₃ v).1, (q₃ v).2⟩

theorem Segment.via (p : Segment i j X) (e : IsoA x x') : Segment i j (X.via e) := p

structure Clean (i : ℕ) (l : List (Gate C)) : Prop where
  lower : ∀ g ∈ l, ∀ k, i ≤ (g.tgt.lab k).tag
  each : ∀ g ∈ l, Distinct g.tgt
  pairwise : l.Pairwise (fun g h => Apart g.tgt h.tgt)

variable {l m n : List (Gate C)}

theorem Clean.nil (i : ℕ) : Clean (C := C) i [] :=
  ⟨by simp, by simp, by simp⟩

private theorem Clean.apart (s : Clean j l) (p : Segment i j X) :
    ∀ g ∈ l, Apart X.state g.tgt :=
  fun g hg => apart_of_tag (fun u => (p.2.2 u).2) (s.lower g hg)

theorem Clean.cons (X : Bind x) (f : Mor x y) (p : Segment i j Y) (s : Clean j l) :
    Clean i (box X Y f :: l) where
  lower g hg k := by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (p.2.2 k).1
    · exact p.1.trans (s.lower g hg k)
  each g hg := by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact p.2.1
    · exact s.each g hg
  pairwise := List.pairwise_cons.mpr ⟨s.apart p, s.pairwise⟩

namespace Cert

variable {f : Mor x y}

/-- Conclude equality. -/
theorem finish {g : Mor x y}
    (p : Cert l [] X Y f) (q : Cert m [] X Y g) (perm : l.Perm m)
    (s : Segment 0 j X) (t : Clean j l) : f = g := by
  obtain ⟨r, hr, p⟩ := p
  obtain ⟨r', hr', q⟩ := q
  rw [List.append_nil] at hr hr'
  subst r r'
  have h := p.unique q perm ⟨s.2.1, t.each, t.apart s, t.pairwise⟩
  exact Y.iso.inv_isIso.cancel_right.mp (X.iso.hom_isIso.cancel_left.mp h)

theorem gate (l : List (Gate C)) (X : Bind x) (Y : Bind y) (f : Mor x y) :
    Cert (box X Y f :: l) l X Y f :=
  ⟨_, rfl, Path.gate (box X Y f)⟩

theorem seq {g : Mor y z} (p : Cert l m X Y f) (q : Cert m n Y Z g) :
    Cert l n X Z (f ≫ₐ g) := by
  obtain ⟨r, rfl, p⟩ := p
  obtain ⟨s, rfl, q⟩ := q
  have h : tag X Z (f ≫ₐ g) = tag X Y f ≫ₐ tag Y Z g := by simp [tag]
  exact ⟨r ++ s, (List.append_assoc ..).symm, by rw [h]; exact p.seq q⟩

theorem tensor {X' : Bind x'} {Y' : Bind y'} {g : Mor x' y'}
    (p : Cert l m X Y f) (q : Cert m n X' Y' g) :
    Cert l n (X.pair X') (Y.pair Y') (f ⊗ₐ g) := by
  obtain ⟨r, rfl, p⟩ := p
  obtain ⟨s, rfl, q⟩ := q
  have h : tag (X.pair X') (Y.pair Y') (f ⊗ₐ g) = tag X Y f ⊗ₐ tag X' Y' g := by
    unfold tag
    rw [tMap_seq, tMap_seq]
    rfl
  exact ⟨r ++ s, (List.append_assoc ..).symm, by rw [h]; exact p.tensor q⟩

end Cert

/-- A structural change of binding along an isomorphism. -/
def Rel (X : Bind x) (Y : Bind y) (a : IsoA x y) : Prop :=
  ∃ e : X.state.Iso Y.state,
    X.iso.hom ≫ₐ a.hom = move e ≫ₐ Y.iso.hom

namespace Rel

variable {a : IsoA x y}

theorem rel_of_hom (p : Rel X Y a) {a' : IsoA x y} (h : a.hom = a'.hom) : Rel X Y a' :=
  IsoA.ext h ▸ p

theorem refl (X : Bind x) : Rel X X (.refl _) :=
  ⟨.refl _, by rw [move_refl]; simp⟩

theorem trans {b : IsoA y z} (p : Rel X Y a) (q : Rel Y Z b) :
    Rel X Z (a.trans b) := by
  obtain ⟨e, he⟩ := p
  obtain ⟨d, hd⟩ := q
  exact ⟨e.trans d, by rw [IsoA.trans_hom, raₐ% he, hd, move_trans, Mor.seq_assoc]⟩

theorem symm (p : Rel X Y a) : Rel Y X a.symm := by
  obtain ⟨e, he⟩ := p
  refine ⟨e.symm, ?_⟩
  rw [IsoA.seq_hom_eq_iff, IsoA.symm_inv, Mor.seq_assoc, he,
    ← raₐ% move_trans, e.symm_trans, move_refl, Mor.aid_seq]

theorem tensor {X' : Bind x'} {Y' : Bind y'} {b : IsoA x' y'}
    (p : Rel X Y a) (q : Rel X' Y' b) :
    Rel (X.pair X') (Y.pair Y') (a.tensor b) := by
  obtain ⟨e, he⟩ := p
  obtain ⟨d, hd⟩ := q
  refine ⟨e.pair d, ?_⟩
  rw [move_pair]
  change X.iso.hom ⊗ₐ X'.iso.hom ≫ₐ a.hom ⊗ₐ b.hom =
    _ ≫ₐ Y.iso.hom ⊗ₐ Y'.iso.hom
  rw [← tMap_seq, he, hd, tMap_seq]

theorem via (X : Bind x) (a : IsoA x y) : Rel X (X.via a) a := by
  refine ⟨Ctx.Iso.refl X.state, ?_⟩
  change _ = move (.refl X.state) ≫ₐ X.iso.hom ≫ₐ a.hom
  rw [move_refl, Mor.aid_seq]

theorem assoc (X : Bind x) (Y : Bind y) (Z : Bind z) :
    Rel ((X.pair Y).pair Z) (X.pair (Y.pair Z)) (tAssoc ..) := by
  refine ⟨Ctx.Iso.assoc X.state Y.state Z.state, ?_⟩
  rw [move, Ctx.Iso.coh_assoc]
  exact tAssoc_nat X.iso.hom Y.iso.hom Z.iso.hom

theorem braid (X : Bind x) (Y : Bind y) :
    Rel (X.pair Y) (Y.pair X) (tBraid ..) := by
  refine ⟨Ctx.Iso.braid X.state Y.state, ?_⟩
  rw [move, Ctx.Iso.coh_braid]
  exact tBraid_nat X.iso.hom Y.iso.hom

theorem lunit (X : Bind x) : Rel (.pair .one X) X (tLUnit _) := by
  refine ⟨Ctx.Iso.lunit X.state, ?_⟩
  rw [move, Ctx.Iso.coh_lunit]
  exact tLUnit_nat X.iso.hom

theorem runit (X : Bind x) : Rel (X.pair .one) X (tRUnit _) := by
  refine ⟨Ctx.Iso.runit X.state, ?_⟩
  rw [move, Ctx.Iso.coh_runit]
  exact tRUnit_nat X.iso.hom

theorem cert (p : Rel X Y a) (l : List (Gate C)) :
    Cert l l X Y a.hom := by
  obtain ⟨e, he⟩ := p
  refine ⟨[], rfl, ?_⟩
  rw [tag, raₐ% he, Y.iso.hom_inv, Mor.seq_aid]
  exact .pure e

theorem invCert (p : Rel X Y a) (l : List (Gate C)) :
    Cert l l Y X a.inv :=
  p.symm.cert l

end Rel

theorem Cert.id (X : Bind x) (l : List (Gate C)) : Cert l l X X (aid _) :=
  (Rel.refl X).cert l

theorem Rel.conjugate {X' : Bind x'} {Y' : Bind y'}
    {a : IsoA x x'} {b : IsoA y y'} {e : IsoA x y} {e' : IsoA x' y'}
    (p : Rel X Y e) (r : Rel X X' a) (s : Rel Y Y' b)
    (h : e.hom ≫ₐ b.hom = a.hom ≫ₐ e'.hom) :
    Rel X' Y' e' :=
  (r.symm.trans (p.trans s)).rel_of_hom <| by
    rw [IsoA.trans_hom, IsoA.trans_hom, h, IsoA.symm_hom, IsoA.inv_hom_seq]

theorem Cert.conjugate {X' : Bind x'} {Y' : Bind y'}
    {a : IsoA x x'} {b : IsoA y y'} {f : Mor x y} {f' : Mor x' y'}
    (p : Cert l m X Y f) (r : Rel X X' a) (s : Rel Y Y' b)
    (h : f ≫ₐ b.hom = a.hom ≫ₐ f') :
    Cert l m X' Y' f' := by
  have q := (r.invCert l).seq (p.seq (s.cert m))
  rw [h, IsoA.inv_hom_seq] at q
  exact q

end OAI.NumberTheory.Langlands.StringNet
