module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Track
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Wire
public import OAI.NumberTheory.Langlands.SectionContext
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Mounted exits and tracking their images
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

/-- Raw mounted exit to neutral payload. -/
structure Mount (A : R.N) where
  src : Ctx R.Bundle
  clear : src.Neutral
  pay : Mor src.space.gen (R.nGen A)
  ep : pay.Epic
  int : src.space.Integral (R.ofN A) pay

variable [Arith.NeutralTensor R]

namespace Mount
variable {A B : R.N}

def lift (p : Mount A) : Mor p.clear.space.inN A := p.int.lift

lemma map_lift (p : Mount A) : R.nGen.map p.lift = p.pay :=
  p.int.map_lift

@[instance_reducible]
def pair (p : Mount A) (q : Mount B) : Mount (A ⊗ₒ B) where
  src := p.src.pair q.src
  clear := p.clear.pair q.clear
  pay := p.pay ⊗ₐ q.pay
  ep := p.ep.tensor q.ep
  int := p.int.tensor q.int

@[instance_reducible]
def unit : Mount (tUnit R.N) :=
  ⟨.one, fun a ↦ Empty.elim a, aid _, (IsoA.refl _).hom_epic, Arith.Bundle.integral_aid _⟩

@[instance_reducible]
def id (A : R.N) : Mount A :=
  ⟨.leaf (R.ofN A), fun _ ↦ R.neutral_ofN A, aid _, (IsoA.refl _).hom_epic, Arith.Bundle.integral_aid _⟩

end Mount

open Filter
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}

/-- Tickwise raw setups paying out to a limit object. -/
structure Print (X : World R U) where
  tick (i : I) : Mount (X.rep i)

namespace Print

variable (p : Print X)

abbrev src (i : I) := (p.tick i).src

abbrev Cuts := ∀ i, (p.src i).space.Cut

@[instance_reducible]
def pair (q : Print Y) : Print (X ⊗ₒ Y) :=
  ⟨fun i ↦ (p.tick i).pair (q.tick i)⟩

@[instance_reducible]
def unit : Print (tUnit (World R U)) := ⟨fun _ ↦ Mount.unit⟩

@[instance_reducible]
def id (X : World R U) : Print X := ⟨fun _ ↦ Mount.id _⟩

/-- S represented as image of s. -/
def Shows (S : Sb X) (s : p.Cuts) : Prop :=
  Track S fun i ↦ (p.tick i).pay.push (s i)

lemma exists_shows (s : p.Cuts) (h : ∀ i, (p.src i).space.Clear (s i)) :
    ∃ S, p.Shows S s := by
  choose a ha using fun i ↦
    (R.exists_sub_nGen_iff (p.tick i).clear.space.inN _).mpr (h i)
  refine ⟨_, (Track.of_raw X (fun i ↦ (p.tick i).lift.push (a i))).congr_all ?_⟩
  intro i
  rw [R.exact_nGen.sub_push, (p.tick i).map_lift, ha]

omit [Arith.NeutralTensor R] in
lemma Shows.top : p.Shows ⊤ (fun _ ↦ ⊤) := by
  refine (Track.top X).congr_all fun i ↦ ?_
  rw [Mor.push_top, (p.tick i).ep.range]

variable {p} {q : Print Y} {S S' : Sb X} {s s' : p.Cuts}

omit [Arith.NeutralTensor R] in
lemma Shows.congr (h : p.Shows S s) (e : ∀ i, s i = s' i) :
    p.Shows S s' := funext e ▸ h

omit [Arith.NeutralTensor R] in
lemma Shows.le (h : p.Shows S s) (g : p.Shows S' s') (l : ∀ i, s i ≤ s' i) : S ≤ S' :=
  Track.le h g (Eventually.of_forall fun i ↦ (p.tick i).pay.push_mono (l i))

omit [Arith.NeutralTensor R] in
lemma Shows.eq (h : p.Shows S s) (g : p.Shows S' s') (l : ∀ i, s i = s' i) : S = S' :=
  (h.le g fun i ↦ (l i).le).antisymm (g.le h fun i ↦ (l i).ge)

/-- Raw pair, also written as meet of two cylinders. -/
def both (p : Print X) (q : Print Y) (s : p.Cuts) (t : q.Cuts) : (p.pair q).Cuts :=
  fun i ↦ cyl[inl (p.src i) (q.src i)] (s i) ⊓ cyl[inr (p.src i) (q.src i)] (t i)

lemma Shows.pair (h : p.Shows S s) {T : Sb Y} {t : q.Cuts} (g : q.Shows T t) :
    (p.pair q).Shows (S.tensor T) (p.both q s t) := by
  refine (Track.tensor h g).congr_all fun i ↦ ?_
  rw [both, insertA_inl, insertA_inr, ← Sb.tensor_eq_inf, ← Sb.push_tensor]
  rfl

lemma Shows.left (h : p.Shows S s) (q : Print Y) :
    (p.pair q).Shows (S.tensor ⊤)
      (fun i ↦ cyl[inl (p.src i) (q.src i)] (s i)) :=
  (h.pair (.top q)).congr fun i ↦ by rw [both, insertA_top, inf_top_eq]

lemma Shows.right (h : p.Shows S s) (q : Print Y) :
    (q.pair p).Shows ((⊤ : Sb Y).tensor S)
      (fun i ↦ cyl[inr (q.src i) (p.src i)] (s i)) :=
  (Shows.pair (.top q) h).congr fun i ↦ by rw [both, insertA_top, top_inf_eq]

/-- Payload isomorphism underwritten by positional isomorphisms of raw arrangements. -/
def Route (p : Print X) (q : Print Y) (f : IsoA X Y)
    (e : ∀ i, Iso (p.src i) (q.src i)) : Prop :=
  ∃ r : ∀ i, IsoA (gen X i) (gen Y i),
    Arrow f.hom (fun i ↦ (r i).hom) ∧
    Arrow f.inv (fun i ↦ (r i).inv) ∧
    ∀ i, (p.tick i).pay ≫ₐ (r i).hom =
      ((e i).cohGen (fun a ↦ a)).hom ≫ₐ (q.tick i).pay

omit [Arith.NeutralTensor R] in
lemma Shows.route (h : p.Shows S s) {f e} (g : p.Route q f e) :
    q.Shows (f.hom.push S) (fun i ↦ cyl[(e i).emb] (s i)) := by
  obtain ⟨r,a,_,b⟩ := g
  refine (Track.push h a).congr_all fun i ↦ ?_
  dsimp only
  rw [insertA_iso, ← Mor.seq_push, b, Mor.seq_push]

namespace Route
variable {u : Print Z} {v : Print W}

section
omit [Arith.NeutralTensor R]

lemma refl (p : Print X) :
    p.Route p (.refl _) (fun _ ↦ .refl _) :=
  ⟨fun _ ↦ .refl _, Arrow.id _, Arrow.id _, by simp [Iso.cohGen_refl]⟩

lemma trans {f e g d} (h : p.Route q f e) (k : q.Route u g d) :
    p.Route u (f.trans g) (fun i ↦ (e i).trans (d i)) := by
  obtain ⟨r,x,y,z⟩ := h
  obtain ⟨s,a,b,c⟩ := k
  refine ⟨fun i ↦ (r i).trans (s i), x.seq a, b.seq y, fun i ↦ ?_⟩
  rw [Iso.cohGen_trans, IsoA.trans_hom, IsoA.trans_hom,
    ← Mor.seq_assoc, z, Mor.seq_assoc, c, Mor.seq_assoc]

lemma symm {f e} (h : p.Route q f e) :
    q.Route p f.symm (fun i ↦ (e i).symm) := by
  obtain ⟨r,x,y,z⟩ := h
  refine ⟨fun i ↦ (r i).symm, y,x, fun i ↦ ?_⟩
  rw [Iso.cohGen_symm, IsoA.symm_hom, IsoA.symm_hom]
  apply ((e i).cohGen (fun a ↦ a)).hom_epic.cancel.mp
  rw [← Mor.seq_assoc, ← z]
  simp

end

lemma pair {f e g d} (h : p.Route q f e) (k : u.Route v g d) :
    (p.pair u).Route (q.pair v) (f.tensor g) (fun i ↦ (e i).pair (d i)) := by
  obtain ⟨r,x,y,z⟩ := h
  obtain ⟨s,a,b,c⟩ := k
  refine ⟨fun i ↦ (r i).tensor (s i), x.tensor a, y.tensor b, fun i ↦ ?_⟩
  rw [Iso.cohGen_pair]
  change ((p.tick i).pay ⊗ₐ (u.tick i).pay) ≫ₐ ((r i).hom ⊗ₐ (s i).hom) =
    _ ≫ₐ ((q.tick i).pay ⊗ₐ (v.tick i).pay)
  rw [← tMap_seq, z, c, tMap_seq]
  rfl

variable (p q u)

lemma assoc :
    ((p.pair q).pair u).Route (p.pair (q.pair u)) (tAssoc ..)
      (fun i ↦ Iso.assoc (p.src i) (q.src i) (u.src i)) :=
  ⟨fun i ↦ tAssoc (gen X i) (gen Y i) (gen Z i),
    Arrow.tAssoc_hom .., Arrow.tAssoc_inv .., fun i ↦ by
      rw [Iso.cohGen_assoc]
      exact tAssoc_nat (p.tick i).pay (q.tick i).pay (u.tick i).pay⟩

lemma braid :
    (p.pair q).Route (q.pair p) (tBraid ..)
      (fun i ↦ Iso.braid (p.src i) (q.src i)) :=
  ⟨fun i ↦ tBraid (gen X i) (gen Y i),
    Arrow.tBraid_hom .., Arrow.tBraid_inv .., fun i ↦ by
      rw [Iso.cohGen_braid]
      exact tBraid_nat (p.tick i).pay (q.tick i).pay⟩

lemma lunit :
    (unit.pair p).Route p (tLUnit _) (fun i ↦ Iso.lunit (p.src i)) :=
  ⟨fun i ↦ tLUnit (gen X i),
    Arrow.tLUnit_hom _, Arrow.tLUnit_inv _, fun i ↦ by
      rw [Iso.cohGen_lunit]
      exact tLUnit_nat (p.tick i).pay⟩

lemma runit :
    (p.pair unit).Route p (tRUnit _) (fun i ↦ Iso.runit (p.src i)) :=
  ⟨fun i ↦ tRUnit (gen X i),
    Arrow.tRUnit_hom _, Arrow.tRUnit_inv _, fun i ↦ by
      rw [Iso.cohGen_runit]
      exact tRUnit_nat (p.tick i).pay⟩

end Route
end Print

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
