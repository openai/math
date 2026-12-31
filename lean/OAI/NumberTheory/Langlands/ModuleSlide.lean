module

public import OAI.NumberTheory.Langlands.ActionA.Move
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Moving through functors: existence

Properties needed for calibration on DG bounded ultraproducts. In
particular, cancellation on the source side through roofs.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace BiAF

variable {A B C D E C' : Ac}

def Like (s t : BiAF C A D) : Prop := Nonempty (BiAI s t)

namespace Like
variable {s t u : BiAF C A D}

lemma refl (s : BiAF C A D) : s.Like s :=
  ⟨⟨fun _ _ => .refl _, by simp⟩⟩

lemma symm (h : s.Like t) : t.Like s := by
  obtain ⟨p⟩ := h
  refine ⟨⟨fun x a => (p.app x a).symm, ?_⟩⟩
  intro x y a b f g
  apply (p.app x a).hom_isIso.cancel_left.mp
  rw [IsoA.symm_hom, IsoA.symm_hom, IsoA.hom_inv_seq, ← Mor.seq_assoc,
    ← p.natural, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

lemma trans (h : s.Like t) (k : t.Like u) : s.Like u := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := k
  refine ⟨⟨fun x a => (p.app x a).trans (q.app x a), ?_⟩⟩
  intro x y a b f g
  rw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, p.natural, Mor.seq_assoc,
    q.natural, Mor.seq_assoc]

lemma pre (h : s.Like t) (F : AF C' C) (G : AF B A) :
    (s.pre F G).Like (t.pre F G) := by
  obtain ⟨p⟩ := h
  exact ⟨⟨fun x a => p.app (F x) (G a), fun f g => p.natural (F.map f) (G.map g)⟩⟩

lemma post (h : s.Like t) (F : AF D E) : (s.post F).Like (t.post F) := by
  obtain ⟨p⟩ := h
  refine ⟨⟨fun x a => F.iso (p.app x a), ?_⟩⟩
  intro x y a b f g
  exact (F.map_seq _ _).symm.trans
    ((congrArg F.map (p.natural f g)).trans (F.map_seq _ _))

lemma out (s : BiAF C A D) {F G : AF D E} (p : AI F G) :
    (s.post F).Like (s.post G) :=
  ⟨⟨fun x a => p.app (s x a), fun f g => p.natural (s.map f g)⟩⟩

lemma into (s : BiAF C A D) {F G : AF C' C} (p : AI F G) :
    (s.pre F (AF.id A)).Like (s.pre G (AF.id A)) := by
  refine ⟨⟨fun x a => s.iso (p.app x) (.refl a), ?_⟩⟩
  intro x y a b f g
  change s.map (F.map f) g ≫ₐ s.map _ (aid b) = s.map _ (aid a) ≫ₐ s.map (G.map f) g
  rw [← s.map_seq, ← s.map_seq, p.natural, Mor.seq_aid, Mor.aid_seq]

end Like
end BiAF

variable {A C D E C' : Ac}

structure AF.Rafter (i : AF C' C) : Prop where
  ess : i.EssSurj
  span {x y} (f : Mor (i x) (i y)) :
    ∃ (z : C') (a : Mor z x) (b : Mor z y), (i.map a).IsIso ∧ i.map a ≫ₐ f = i.map b

namespace BiAF

variable {s t : BiAF C A D} {i : AF C' C}
  (p : BiAI (s.pre i (AF.id A)) (t.pre i (AF.id A)))

lemma span_nat (r : i.Rafter) {x y a b}
    (f : Mor (i x) (i y)) (g : Mor a b) :
    s.map f g ≫ₐ (p.app y b).hom = (p.app x a).hom ≫ₐ t.map f g := by
  obtain ⟨z,h,k,l,e⟩ := r.span f
  have w : (s.map (i.map h) (aid a)).IsIso := (s.right a).map_isIso l
  have v : s.map _ (aid a) ≫ₐ (p.app x a).hom = _ ≫ₐ t.map _ (aid a) :=
    p.natural h (aid a)
  apply w.cancel_left.mp
  rw [← Mor.seq_assoc, ← s.map_seq, ← Mor.seq_assoc (s.map (i.map h) _) _ _, v,
    Mor.seq_assoc, ← t.map_seq, e, Mor.aid_seq]
  exact p.natural k g

lemma Like.unpre (r : i.Rafter)
    (h : (s.pre i (AF.id A)).Like (t.pre i (AF.id A))) : s.Like t := by
  obtain ⟨p⟩ := h
  let X := fun x => (r.ess x).choose
  let e : (x : C) → IsoA (i (X x)) x := fun x => (r.ess x).choose_spec.some
  refine ⟨⟨fun x a =>
    (s.iso (e x).symm (.refl a)).trans ((p.app (X x) a).trans (t.iso (e x) (.refl a))), ?_⟩⟩
  intro x y a b f g
  have m := span_nat p r ((e x).hom ≫ₐ f ≫ₐ (e y).inv) g
  change s.map f g ≫ₐ s.map (e y).inv (aid b) ≫ₐ _ ≫ₐ t.map (e y).hom (aid b) =
    (s.map (e x).inv (aid a) ≫ₐ _ ≫ₐ t.map (e x).hom (aid a)) ≫ₐ _
  simp only [Mor.seq_assoc]
  apply ((s.right a).iso (e x)).hom_isIso.cancel_left.mp
  change s.map (e x).hom (aid a) ≫ₐ _ = s.map (e x).hom (aid a) ≫ₐ _
  rw [← Mor.seq_assoc (s.map f g), ← s.map_seq, Mor.seq_aid,
    ← Mor.seq_assoc, ← s.map_seq, Mor.aid_seq, ← Mor.seq_assoc, m,
    Mor.seq_assoc, ← t.map_seq, ← t.map_seq, Mor.aid_seq, Mor.seq_aid,
    ← Mor.seq_assoc (s.map _ _), ← s.map_seq]
  simp

end BiAF

namespace ActionA

variable [Tensor A]

/-- There exists a move for F. -/
def Slide (s : ActionA C A) (t : ActionA D A) (F : AF C D) : Prop :=
  Nonempty (s.Move t F)

namespace Slide
variable {s : ActionA C A} {t : ActionA D A} {u : ActionA E A}
  {F : AF C D} {G : AF D E}

lemma like (h : s.Slide t F) :
    (t.pre F (AF.id A)).Like (s.post F) := h

lemma iso (h : s.Slide t F) {F' : AF C D} (p : AI F F') : s.Slide t F' :=
  ((BiAF.Like.into t.toBiAF p).symm.trans h.like).trans (.out s.toBiAF p)

lemma refl (s : ActionA C A) : s.Slide s (AF.id C) :=
  BiAF.Like.refl s.toBiAF

lemma trans (f : s.Slide t F) (g : t.Slide u G) : s.Slide u (F.seq G) :=
  (g.like.pre F (AF.id A)).trans (f.like.post G)

lemma unpre (h : s.Slide u (F.seq G)) (f : s.Slide t F) (r : F.Rafter) : t.Slide u G :=
  BiAF.Like.unpre (s := u.pre G (AF.id A)) (t := t.post G) r
    (h.like.trans (f.like.post G).symm)

lemma post_test (h : s.Slide u (F.seq G)) (g : t.Slide u G) :
    ((t.pre F (AF.id A)).post G).Like ((s.post F).post G) :=
  (g.like.pre F (AF.id A)).symm.trans h.like

end Slide
end ActionA
end OAI.NumberTheory.Langlands
